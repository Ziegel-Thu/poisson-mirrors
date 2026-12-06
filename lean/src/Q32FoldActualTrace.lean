import Q32ActualFoldLocalRays

noncomputable section
open Classical Set Filter Topology MeasureTheory
open scoped NNReal Topology
namespace Q32.Geometry
open FlatSurface Billiard

variable (E : MirrorEnvironment) [Finite E.Index]
    [Nonempty (q32_legacyEnvironment E).Index] [Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E))]
    (q : Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]

local notation "M" => q32_legacyEnvironment E
local notation "Y" => Q32Legacy.MirrorDouble M q
local notation "N" => Q32Legacy.q32_actualDoubleSingular M q

theorem q32_globalTrace_of_actual_straight_path (P : Q32Legacy.Q32AtlasStraightPath M q)
    (z : Phase) (hz : z.1 ∈ E.vacant) (hpos : P.folded 0 = z.1)
    (hdir : Q32RightRay (q32_foldedForward E q P) 0 z.2) :
    GlobalTrace E z (q32_foldedForward E q P) := by
  let X := q32_foldedForward E q P
  have h0 : P.folded 0 ∉ E.mirrors := by rw [hpos]; exact hz
  have hx (a : ℝ≥0) : ∃ α, Q32RightRay X a α := by
    by_cases ha : P.folded a ∈ E.mirrors
    · obtain ⟨_,β,_,_,_,_,hR⟩ := q32_actualFold_bounceRays E q P h0 a ha
      exact ⟨β,hR⟩
    · obtain ⟨α,hα⟩ := q32_actualFold_offRay E q P a ha
      exact ⟨α,hα.mono (fun _ ht _ => ht)⟩
  let D := fun t => (hx t).choose
  have hD (t : ℝ≥0) : Q32RightRay X t (D t) := (hx t).choose_spec
  let G : Q32FoldGerms E z X := {
    D := D
    continuous_X := ((Q32Legacy.mirrorDoubleFold_lipschitz M q).continuous.comp
      (continuous_subtype_val.comp (P.continuous_path.comp continuous_subtype_val)))
    initial_position := hpos
    initial_direction := q32_rightRay_unique (hD 0) hdir
    initial_vacant := hz
    out_germ := fun t => q32_rightRay_profile hD (hD t)
    free_germ := by
      intro a ha
      obtain ⟨α,hα⟩ := q32_actualFold_offRay E q P a ha
      exact q32_bothRay_profile hD hα
    contact_germ := by
      intro a _ ha
      obtain ⟨α,β,i,hOrd,hRefl,hL,hR⟩ := q32_actualFold_bounceRays E q P h0 a ha
      exact ⟨α,i,hOrd,(q32_rightRay_unique (hD a) hR).trans hRefl,q32_leftRay_angle hD hL⟩ }
  exact q32_globalTrace_of_foldGerms G (Q32Legacy.q32_straightPath_contacts_finite M q P h0)

section Production
local instance : ChartedSpace Plane (RegularPart Y N) := Q32Legacy.q32_actualMirrorCharted M q
local instance : MeasurableSpace Y := borel Y
local instance : BorelSpace Y := ⟨rfl⟩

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
end Production

#print axioms q32_actualFirstLift_globalTrace
end Q32.Geometry
