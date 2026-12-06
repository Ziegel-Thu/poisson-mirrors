import Q32EndFreeDynamics
import Q32PhysicalLiftMeasure
import Q32VerifiedFiniteMirror
import Q32FoldActualTrace
import FiniteEscape
import Q32FullTraceReduction

noncomputable section
open Classical Set Filter Topology MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff BigOperators
namespace Q32.EndFree
open FlatSurface
open Geometry Billiard FourierParallel
private theorem q32_chart_target_null_of_liouville_null
    {X : Type*} [MetricSpace X] {sing : Finset X}
    [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : DirectionChart (RegularPart X sing)) (A : Set (RegularPhase surface))
    (hA : MeasurableSet A) (hnull : μ.liouville A = 0) :
    ∃ N : Set (Plane × Direction), MeasurableSet N ∧ physicalPhaseMeasure N = 0 ∧
      ∀ (z : Plane) (hz : z ∈ e.val.target) (θ : Direction),
        directionMk surface.regularFlat e (e.val.symm z) (e.val.map_target hz) θ ∈ A →
        (z,θ) ∈ N := by
  letI : ProperSpace X := surface.proper
  let F := directionChartMap surface.regularFlat e
  let G := parallelChartProductMap e
  let N := G '' (F ⁻¹' A)
  have hF : Measurable F := (directionChartMap_continuous surface.regularFlat e).measurable
  have hN : MeasurableSet N := (parallelChartProductMap_measurableEmbedding e).measurableSet_image.mpr (hF hA)
  refine ⟨N,hN,?_,?_⟩
  · have hvol : physicalPhaseMeasure.restrict (e.val.target ×ˢ (univ : Set Direction)) =
        ((volume : Measure Plane).restrict e.val.target).prod FlatSurface.angleHaar :=
      (Measure.restrict_prod_eq_prod_univ e.val.target).symm
    have hsub : N ⊆ e.val.target ×ˢ (univ : Set Direction) := by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨e.val.map_source w.1.property,trivial⟩
    have heq : (((volume : Measure Plane).restrict e.val.target).prod FlatSurface.angleHaar) N = physicalPhaseMeasure N := by
      rw [← hvol,Measure.restrict_apply hN,inter_eq_left.mpr hsub]
    have hc : μ.liouville.restrict {q | directionProj surface.regularFlat q ∈ e.val.source} =
        Measure.map F ((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod FlatSurface.angleHaar) :=
      μ.liouville_chart e
    rw [← heq,← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq,
      Measure.map_apply (parallelChartProductMap_measurableEmbedding e).measurable hN,
      show G ⁻¹' N = F ⁻¹' A from (parallelChartProductMap_measurableEmbedding e).injective.preimage_image _,
      ← Measure.map_apply hF hA,← hc,Measure.restrict_apply hA]
    exact measure_mono_null inter_subset_left hnull
  · intro z hz θ hθ
    refine ⟨(⟨e.val.symm z,e.val.map_target hz⟩,θ),hθ,?_⟩
    exact Prod.ext (e.val.right_inv hz) rfl


section Component
variable (E : MirrorEnvironment) [Finite E.Index]
    [Nonempty (q32_legacyEnvironment E).Index] [Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E))]
    (q : Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]

local notation "M" => q32_legacyEnvironment E
local notation "Y" => Q32Legacy.MirrorDouble M q
local notation "N" => Q32Legacy.q32_actualDoubleSingular M q


section Production
local instance : ChartedSpace Plane (RegularPart Y N) := Q32Legacy.q32_actualMirrorCharted M q
local instance : MeasurableSpace Y := borel Y
local instance : BorelSpace Y := ⟨rfl⟩
def q32_liftViaFirstChart (S : EuclideanConeSurface (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))
    (h : (Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q) ∈ atlas Plane (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q))) (z : Phase) : RegularPhase S :=
  let e : DirectionChart (RegularPart (Q32Legacy.MirrorDouble (q32_legacyEnvironment E) q) (Q32Legacy.q32_actualDoubleSingular (q32_legacyEnvironment E) q)) := ⟨(Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q),h⟩
  directionMk S.regularFlat e ((Q32Legacy.q32_actualFirstSheetChart (q32_legacyEnvironment E) q).symm z.1)
    (by
      change Q32Legacy.q32_actualFirstSheetInv (q32_legacyEnvironment E) q z.1 ∈ range (Q32Legacy.q32_actualFirstSheetReg (q32_legacyEnvironment E) q)
      unfold Q32Legacy.q32_actualFirstSheetInv
      split <;> exact mem_range_self _) z.2


def q32_actualAtlasStraightPath (S : EuclideanConeSurface Y N) (w : RegularPhase S)
    (hfull : ∀ t, w ∈ q32ActualPartialDomain S t) : Q32Legacy.Q32AtlasStraightPath M q where
  path := fun t => directionProj S.regularFlat (q32ActualPartialMap S t w)
  continuous_path := by
    let K := q32_chartTrajectory_seed S.regularFlat
    have he := (q32_actual_trajectory_open_continuous S.regularFlat).2
    have hm : MapsTo (fun t : ℝ => (t,w)) univ (q32TrajectoryDomain K) := fun _ _ => hfull _
    have hc : Continuous (fun t : ℝ => q32TrajectoryEval K (t,w)) :=
      continuousOn_univ.mp (he.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    apply (directionProj_continuous S.regularFlat).comp (hc.congr ?_)
    intro t
    exact (q32ActualPartialMap_on S t w (hfull t)).symm
  affine := by
    intro t A ht
    let e : DirectionChart (RegularPart Y N) := ⟨A.chart,mem_range_self A⟩
    exact q32_actualMap_affine_germ S w hfull t e ht

theorem q32_actualFirstLift_globalTrace (S : EuclideanConeSurface Y N)
    (hFst : Q32Legacy.q32_actualFirstSheetChart M q ∈ atlas Plane (RegularPart Y N))
    (z : Phase) (hz : z.1 ∈ E.vacant)
    (hU : z.1 ∈ Q32Legacy.vacantComponent M q)
    (hfull : ∀ t, q32_liftViaFirstChart E q S hFst z ∈ q32ActualPartialDomain S t) :
    GlobalTrace E z (fun t : ℝ≥0 => Q32Legacy.mirrorDoubleFold M q
      (phaseProj S (q32ActualPartialMap S t (q32_liftViaFirstChart E q S hFst z)))) := by
  let e : DirectionChart (RegularPart Y N) := ⟨Q32Legacy.q32_actualFirstSheetChart M q,hFst⟩
  let p := e.val.symm z.1
  have hp : p ∈ e.val.source := e.val.map_target hU
  let w := q32_liftViaFirstChart E q S hFst z
  have hw : w = directionMk S.regularFlat e p hp z.2 := rfl
  let P := q32_actualAtlasStraightPath E q S w hfull
  have he : e.val p = z.1 := e.val.right_inv hU
  have hfold (p' : RegularPart Y N) : e.val p' = Q32Legacy.mirrorDoubleFold M q p'.val := rfl
  have hzero : q32ActualPartialMap S 0 w = w :=
    (q32ActualPartialMap_on S _ _ (hfull 0)).trans (q32SurfaceTrajectory S w).initial
  have hpos : P.folded 0 = z.1 := by
    change e.val (directionProj S.regularFlat (q32ActualPartialMap S 0 w)) = _
    rw [hzero,hw,directionProj_mk]
    exact he
  have hdir : Q32RightRay (q32_foldedForward E q P) 0 z.2 := by
    have hg := q32_actualMap_affine_germ_repr S w hfull 0 e p hp z.2 (hzero.trans hw)
    have hcont : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝 0) (𝓝 0) :=
      continuous_subtype_val.continuousAt
    unfold Q32RightRay
    filter_upwards [hcont.eventually hg] with t ht _
    change e.val (directionProj S.regularFlat (q32ActualPartialMap S t w)) =
      ray (P.folded 0,z.2) ((t : ℝ)-(0 : ℝ≥0))
    rw [hpos,NNReal.coe_zero,sub_zero]
    change e.val (directionProj S.regularFlat (q32ActualPartialMap S t w)) = z.1 + (t : ℝ) • directionVector z.2
    simpa only [add_zero,he,ray,Prod.fst,Prod.snd] using ht.2
  exact q32_globalTrace_of_actual_straight_path E q P z hz hpos hdir


/-- The geometric double for any connected vacant component: actual regular
charts and finite metric cones already exist, independently of an exterior end. -/
def componentSurface : EuclideanConeSurface Y N where
  proper := inferInstance
  connected := Q32Legacy.mirrorDouble_connectedSpace M q
  intrinsic := Q32Legacy.mirrorDouble_near_minimal_path M q
  regularFlat := Q32Legacy.q32_actualMirrorOriented M q
  regular_local_metric := Q32Legacy.q32_actualMirrorLocalMetric M q
  cone := q32_verifiedDoubleCones E q

theorem component_ae_globalTrace :
    ∀ᵐ z ∂physicalPhaseMeasure,
      z.1 ∈ Q32Legacy.vacantComponent M q →
        ∃ X : ℝ≥0 → Plane, GlobalTrace E z X := by
  let S := componentSurface E q
  have hFst : Q32Legacy.q32_actualFirstSheetChart M q ∈ atlas Plane (RegularPart Y N) :=
    ⟨Q32Legacy.q32_actualSheetChart M q true, rfl⟩
  let e : DirectionChart (RegularPart Y N) := ⟨Q32Legacy.q32_actualFirstSheetChart M q,hFst⟩
  obtain ⟨μ⟩ := q32_construct_flatMeasures S
  let A := {w : RegularPhase S | ¬∀ t, w ∈ q32ActualPartialDomain S t}
  let B := toMeasurable μ.liouville A
  have hA : μ.liouville A = 0 := ae_iff.mp (ae_actual_full_domain S μ)
  have hB : μ.liouville B = 0 := (measure_toMeasurable A).trans hA
  obtain ⟨N₀,hNm,hN,hmap⟩ :=
    q32_chart_target_null_of_liouville_null S μ e B (measurableSet_toMeasurable _ _) hB
  have hae : ∀ᵐ z ∂physicalPhaseMeasure, z ∉ N₀ := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hN
  filter_upwards [hae] with z hz hc
  have hv : z.1 ∈ E.vacant := by
    have hc' := connectedComponentIn_subset _ _ hc
    exact (q32_legacy_vacant E) ▸ hc'
  have hfull : ∀ t, q32_liftViaFirstChart E q S hFst z ∈ q32ActualPartialDomain S t := by
    by_contra hn
    have hA' : q32_liftViaFirstChart E q S hFst z ∈ A := hn
    have he' : z.1 ∈ e.val.target := hc
    apply hz
    exact hmap z.1 he' z.2 (subset_toMeasurable μ.liouville A hA')
  exact ⟨_, q32_actualFirstLift_globalTrace E q S hFst z hv hc hfull⟩
end Production
end Component

theorem finite_all_components_trace : Q32FiniteAllComponentsTrace := by
  intro E hfin hGP
  letI : Finite E.Index := hfin
  by_cases he : Nonempty E.Index
  · letI : Nonempty (q32_legacyEnvironment E).Index := he
    letI : Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E)) :=
      ⟨q32_legacy_generalPosition E hGP⟩
    let V (q : E.vacant) := Q32Legacy.vacantComponent (q32_legacyEnvironment E) q.val
    have hOpen (q : E.vacant) : IsOpen (V q) :=
      (q32_legacyEnvironment E).finite_vacantComponent_isOpen q.val
    have hq (q : E.vacant) : q.val ∈ (q32_legacyEnvironment E).vacant := by
      rw [q32_legacy_vacant]; exact q.property
    have hcover : E.vacant ⊆ ⋃ q : E.vacant, V q := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_connectedComponentIn (hq ⟨x,hx⟩)⟩
    obtain ⟨I,hI,hcovers⟩ := (IsLindelof.of_coe : IsLindelof E.vacant).elim_countable_subcover V hOpen hcover
    letI : Countable I := hI.to_subtype
    have hf (q : I) :
        ∀ᵐ z ∂physicalPhaseMeasure, z.1 ∈ V q.val →
          ∃ X : ℝ≥0 → Plane, GlobalTrace E z X := by
      letI : Fact (IsOpen (V q.val)) := ⟨hOpen q.val⟩
      letI : Fact (IsConnected (V q.val)) := ⟨Q32Legacy.vacantComponent_connected (hq q.val)⟩
      exact component_ae_globalTrace E q.val.val
    filter_upwards [ae_all_iff.mpr hf] with z hz hv
    obtain ⟨q,hqI,hv'⟩ := mem_iUnion₂.mp (hcovers hv)
    exact hz ⟨q,hqI⟩ hv'
  · letI : IsEmpty E.Index := not_nonempty_iff.mp he
    have h := finite_globalTrace_escape E hGP
    filter_upwards [h] with z hz _
    obtain ⟨X,hX,_⟩ := hz (q32_emptyInUnbounded E z.1)
    exact ⟨X,hX⟩

theorem ae_fullPhase_globalTrace (E : MirrorEnvironment) (hGP : GeneralPosition E) :
    ∀ᵐ z ∂physicalPhaseMeasure, z.1 ∈ E.vacant →
      ∃ X : ℝ≥0 → Plane, GlobalTrace E z X :=
  full_trace_ae_from_finite_all_components finite_all_components_trace E hGP

#print axioms finite_all_components_trace
#print axioms ae_fullPhase_globalTrace

end Q32.EndFree
