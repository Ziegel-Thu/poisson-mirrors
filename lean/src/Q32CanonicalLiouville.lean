import Q32CanonicalFlatArea
import Q32CountableMeasureGlue
import ParallelChartMeasure
import FourierParallelFiberRotation

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
  [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

def q32PhaseChartDomain (h : OrientedFlatAtlas S) (e : DirectionChart S) :
    Set (DirectionBundle h) := directionProj h ⁻¹' e.val.source

def q32PhaseChartMeasure (h : OrientedFlatAtlas S) (area : Measure S) (e : DirectionChart S) :
    Measure (DirectionBundle h) :=
  Measure.map (directionChartMap h e) ((area.comap (Subtype.val : e.val.source → S)).prod angleHaar)

private def q32FiberMass (h : OrientedFlatAtlas S) (e : DirectionChart S)
    (A : Set (DirectionBundle h)) (p : S) : ℝ≥0∞ := by
  classical
  exact if hp : p ∈ e.val.source then angleHaar ((fun θ : Direction => directionMk h e p hp θ) ⁻¹' A)
  else 0

private theorem q32_chartMeasure_overlap_apply (h : OrientedFlatAtlas S) (area : Measure S)
    (e f : DirectionChart S) (A : Set (DirectionBundle h)) (hA : MeasurableSet A) :
    ((q32PhaseChartMeasure h area e).restrict (q32PhaseChartDomain h e ∩ q32PhaseChartDomain h f)) A =
      ∫⁻ p in e.val.source ∩ f.val.source, q32FiberMass h e A p ∂area := by
  let D := q32PhaseChartDomain h e ∩ q32PhaseChartDomain h f
  have hD : MeasurableSet D := (isOpen_directionProj_source h e).measurableSet.inter
    (isOpen_directionProj_source h f).measurableSet
  let F := directionChartMap h e
  have hF : Measurable F := (directionChartMap_continuous h e).measurable
  let ν := area.comap (Subtype.val : e.val.source → S)
  let I : Set e.val.source := Subtype.val ⁻¹' f.val.source
  have hI : MeasurableSet I := measurable_subtype_coe f.val.open_source.measurableSet
  change ((Measure.map F (ν.prod angleHaar)).restrict D) A = _
  rw [Measure.restrict_apply hA,Measure.map_apply hF (hA.inter hD),Measure.prod_apply (hF (hA.inter hD))]
  have hlin : (∫⁻ x : e.val.source, angleHaar ((fun θ : Direction => (x,θ)) ⁻¹'
      (F ⁻¹' (A ∩ D))) ∂ν) = ∫⁻ x in I, q32FiberMass h e A x.val ∂ν := by
    rw [← lintegral_indicator hI]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx,q32FiberMass,dif_pos x.property]
      congr 1
      ext θ
      change F (x,θ) ∈ A ∩ D ↔ directionMk h e x x.property θ ∈ A
      simp only [D,q32PhaseChartDomain,mem_inter_iff,mem_preimage,F,directionChartMap,directionProj_mk,
        x.property,true_and,and_true]
      exact ⟨fun h => h.1, fun h => ⟨h,hx⟩⟩
    · rw [indicator_of_notMem hx]
      have he : ((fun θ : Direction => (x,θ)) ⁻¹' (F ⁻¹' (A ∩ D))) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro θ hθ
        change F (x,θ) ∈ A ∩ D at hθ
        exact hx hθ.2.2
      rw [he,measure_empty]
  rw [hlin,setLIntegral_subtype e.val.open_source.measurableSet]
  have himg : (Subtype.val : e.val.source → S) '' I = e.val.source ∩ f.val.source := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨he,hf⟩
      exact ⟨⟨p,he⟩,hf,rfl⟩
  rw [himg]

private theorem q32_fiberMass_eq_overlap (h : OrientedFlatAtlas S) (e f : DirectionChart S)
    (A : Set (DirectionBundle h)) (hA : MeasurableSet A) (p : S)
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) :
    q32FiberMass h e A p = q32FiberMass h f A p := by
  let γ := (flatChartMotion h e.property f.property p he hf).angle
  have ht (θ : Direction) : directionMk h e p he θ = directionMk h f p hf (θ+γ) :=
    (directionMk_eq_iff h e f p p he hf θ (θ+γ)).mpr ⟨rfl,rfl⟩
  have hm : Measurable (fun θ : Direction => directionMk h f p hf θ) :=
    ((directionChartMap_continuous h f).comp
      (show Continuous (fun θ : Direction => (⟨p,hf⟩,θ)) from
        continuous_const.prodMk continuous_id)).measurable
  have hγ : MeasurePreserving (fun θ : Direction => θ + γ) angleHaar angleHaar := by
    change MeasurePreserving (fun θ : AddCircle (2*Real.pi) => θ + (show AddCircle (2*Real.pi) from γ))
      AddCircle.haarAddCircle AddCircle.haarAddCircle
    exact measurePreserving_add_right _ _
  rw [q32FiberMass,q32FiberMass,dif_pos he,dif_pos hf]
  have heq : (fun θ : Direction => directionMk h e p he θ) ⁻¹' A =
      (fun θ : Direction => θ+γ) ⁻¹' ((fun θ : Direction => directionMk h f p hf θ) ⁻¹' A) := by
    ext θ
    exact Iff.of_eq (congrArg (· ∈ A) (ht θ))
  rw [heq,hγ.measure_preimage (hm hA).nullMeasurableSet]

theorem q32_chartMeasure_compatible (h : OrientedFlatAtlas S) (area : Measure S) (e f : DirectionChart S) :
    (q32PhaseChartMeasure h area e).restrict (q32PhaseChartDomain h e ∩ q32PhaseChartDomain h f) =
      (q32PhaseChartMeasure h area f).restrict (q32PhaseChartDomain h e ∩ q32PhaseChartDomain h f) := by
  ext A hA
  rw [q32_chartMeasure_overlap_apply h area e f A hA,
    show ((q32PhaseChartMeasure h area f).restrict (q32PhaseChartDomain h e ∩ q32PhaseChartDomain h f)) A
        = ((q32PhaseChartMeasure h area f).restrict (q32PhaseChartDomain h f ∩ q32PhaseChartDomain h e)) A by rw [inter_comm],
    q32_chartMeasure_overlap_apply h area f e A hA, inter_comm f.val.source e.val.source]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (e.val.open_source.measurableSet.inter f.val.open_source.measurableSet)] with p hp
  exact q32_fiberMass_eq_overlap h e f A hA p hp.1 hp.2

theorem q32_chartMeasure_self_restrict (h : OrientedFlatAtlas S) (area : Measure S)
    (e : DirectionChart S) :
    (q32PhaseChartMeasure h area e).restrict (q32PhaseChartDomain h e) =
      q32PhaseChartMeasure h area e := by
  have hD : MeasurableSet (q32PhaseChartDomain h e) := (isOpen_directionProj_source h e).measurableSet
  unfold q32PhaseChartMeasure
  rw [Measure.restrict_map (directionChartMap_continuous h e).measurable hD]
  rw [show (directionChartMap h e ⁻¹' q32PhaseChartDomain h e) = univ by
    ext p
    simp [q32PhaseChartDomain,directionChartMap,p.1.property],Measure.restrict_univ]

theorem q32_exists_canonicalLiouville (h : OrientedFlatAtlas S) (area : Measure S) :
    ∃ liouville : Measure (DirectionBundle h), ∀ e : DirectionChart S,
      liouville.restrict (q32PhaseChartDomain h e) = q32PhaseChartMeasure h area e := by
  obtain ⟨C,hC,_,hcover⟩ := direction_countable_chart_cover h
  letI : Countable C := hC.to_subtype
  let U (e : C) := q32PhaseChartDomain h e.val
  let μ (e : C) := q32PhaseChartMeasure h area e.val
  have hU (e : C) : MeasurableSet (U e) := (isOpen_directionProj_source h e.val).measurableSet
  have hcov : (⋃ e : C, U e) = univ := by
    change (⋃ e : C, {q | directionProj h q ∈ e.val.val.source}) = univ
    simpa only [Set.iUnion_subtype] using hcover
  have hcomp (e f : C) := q32_chartMeasure_compatible h area e.val f.val
  refine ⟨countableMeasureGlue U μ,fun e => ?_⟩
  exact (countableMeasureGlue_restrict_of_compatible U μ hU hcov hcomp (q32PhaseChartDomain h e)
    (isOpen_directionProj_source h e).measurableSet (q32PhaseChartMeasure h area e)
    (fun f => q32_chartMeasure_compatible h area e f.val)).trans (q32_chartMeasure_self_restrict h area e)

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_construct_flatMeasures (surface : EuclideanConeSurface X sing) :
    Nonempty (FlatMeasures surface.regularFlat) := by
  letI : ProperSpace X := surface.proper
  obtain ⟨μ,hμ⟩ := q32_exists_canonicalLiouville surface.regularFlat (q32CanonicalArea surface)
  exact ⟨⟨q32CanonicalArea surface,μ,q32_canonical_area_atlas surface,hμ⟩⟩

#print axioms q32_chartMeasure_compatible
#print axioms q32_exists_canonicalLiouville
#print axioms q32_construct_flatMeasures
end Q32.FlatSurface
