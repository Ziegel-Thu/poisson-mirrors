import Q32ActualPartialFlow

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Topology
namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_actualMap_comp_full (S : EuclideanConeSurface X sing) (z : RegularPhase S)
    (hfull : ∀ t, z ∈ q32ActualPartialDomain S t) (a u : ℝ) :
    q32ActualPartialMap S (u+a) z =
      q32ActualPartialMap S u (q32ActualPartialMap S a z) := by
  rw [q32ActualPartialMap_on S (u+a) z (hfull _),q32ActualPartialMap_on S a z (hfull _)]
  have hT := q32_maximalTrajectory_transition (q32_chartTrajectory_seed S.regularFlat) z a (hfull a)
  rw [q32ActualPartialMap_on S u _ ((hT.1 u).mp (hfull _))]
  exact hT.2 u (hfull _)

theorem q32_actualChartStep_project (h : OrientedFlatAtlas (RegularPart X sing))
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing) (hp : p ∈ e.val.source)
    (θ : Direction) (t : ℝ) (ht : e.val p + t • directionVector θ ∈ e.val.target) :
    directionProj h (q32_chartStep h e p hp θ t) ∈ e.val.source ∧
    e.val (directionProj h (q32_chartStep h e p hp θ t)) = e.val p + t • directionVector θ := by
  rw [show q32_chartStep h e p hp θ t =
      directionMk h e (e.val.symm (e.val p + t • directionVector θ)) (e.val.map_target ht) θ from dif_pos ht,
    directionProj_mk]
  exact ⟨e.val.map_target ht,e.val.right_inv ht⟩

theorem q32_actualMap_affine_germ_repr (S : EuclideanConeSurface X sing) (z : RegularPhase S)
    (hfull : ∀ t, z ∈ q32ActualPartialDomain S t) (a : ℝ)
    (e : DirectionChart (RegularPart X sing)) (p : RegularPart X sing) (hp : p ∈ e.val.source)
    (θ : Direction) (he : q32ActualPartialMap S a z = directionMk S.regularFlat e p hp θ) :
    ∀ᶠ u : ℝ in 𝓝 0,
      directionProj S.regularFlat (q32ActualPartialMap S (u+a) z) ∈ e.val.source ∧
      e.val (directionProj S.regularFlat (q32ActualPartialMap S (u+a) z)) = e.val p + u • directionVector θ := by
  filter_upwards [q32ActualPartialTrajectory_germ S e p hp θ] with u hu
  rw [q32_actualMap_comp_full S z hfull a u,he,hu.2.1]
  exact q32_actualChartStep_project S.regularFlat e p hp θ u hu.2.2

theorem q32_actualMap_affine_germ (S : EuclideanConeSurface X sing) (z : RegularPhase S)
    (hfull : ∀ t, z ∈ q32ActualPartialDomain S t) (a : ℝ)
    (e : DirectionChart (RegularPart X sing))
    (ha : directionProj S.regularFlat (q32ActualPartialMap S a z) ∈ e.val.source) :
    ∃ θ : Direction, ∀ᶠ u : ℝ in 𝓝 0,
      directionProj S.regularFlat (q32ActualPartialMap S (u+a) z) ∈ e.val.source ∧
      e.val (directionProj S.regularFlat (q32ActualPartialMap S (u+a) z)) =
        e.val (directionProj S.regularFlat (q32ActualPartialMap S a z)) + u • directionVector θ := by
  let h := S.regularFlat
  let z' := q32ActualPartialMap S a z
  let p := directionProj h z'
  obtain ⟨u,hu⟩ := directionLocalMk_surjective h e ⟨z',ha⟩
  have hrep : directionMk h e u.1.val u.1.property u.2 = z' := congrArg Subtype.val hu
  have hb : u.1.val = p := by
    simpa only [directionProj_mk] using congrArg (directionProj h) hrep
  refine ⟨u.2, q32_actualMap_affine_germ_repr S z hfull a e p ha u.2 ?_⟩
  exact hrep.symm.trans (by congr 1)

#print axioms q32_actualMap_affine_germ_repr
#print axioms q32_actualMap_affine_germ
end Q32.FlatSurface
