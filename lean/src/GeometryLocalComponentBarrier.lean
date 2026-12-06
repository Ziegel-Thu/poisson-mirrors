import GeometryPathBarrier

/-! Real local connected components force a radius barrier for all admissible paths. -/

open Set
open scoped ENNReal unitInterval

namespace Q32Legacy

noncomputable section

/-- A path in `U` between different local connected components must leave the ball. -/
theorem path_exits_ball_of_local_components_ne
    (U : Set ℂ) (x y : U) (c : ℂ) (R : ℝ)
    (hx : (x : ℂ) ∈ Metric.ball c R) (hy : (y : ℂ) ∈ Metric.ball c R)
    (hne : connectedComponentIn (U ∩ Metric.ball c R) (x : ℂ) ≠
      connectedComponentIn (U ∩ Metric.ball c R) (y : ℂ))
    (γ : Path (x : ℂ) (y : ℂ)) (hγ : Set.range γ ⊆ U) :
    ∃ t : unitInterval, R ≤ dist (γ t) c := by
  by_contra hnot
  have hsub : Set.range γ ⊆ U ∩ Metric.ball c R := by
    rintro z ⟨t, rfl⟩
    refine ⟨hγ ⟨t, rfl⟩, ?_⟩
    exact Metric.mem_ball.mpr (lt_of_not_ge fun ht => hnot ⟨t, ht⟩)
  have hxγ : (x : ℂ) ∈ Set.range γ := ⟨0, γ.source⟩
  have hyγ : (y : ℂ) ∈ Set.range γ := ⟨1, γ.target⟩
  have hcomponent : (y : ℂ) ∈ connectedComponentIn (U ∩ Metric.ball c R) (x : ℂ) :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn hxγ hsub hyγ
  exact hne (connectedComponentIn_eq hcomponent)

/-- The local-component barrier gives an intrinsic extended-distance lower bound. -/
theorem intrinsicEDist_lower_of_local_components_ne
    (U : Set ℂ) (x y : U) (c : ℂ) (R : ℝ)
    (hx : (x : ℂ) ∈ Metric.ball c R) (hy : (y : ℂ) ∈ Metric.ball c R)
    (hne : connectedComponentIn (U ∩ Metric.ball c R) (x : ℂ) ≠
      connectedComponentIn (U ∩ Metric.ball c R) (y : ℂ)) :
    ENNReal.ofReal (2 * R - dist (x : ℂ) c - dist (y : ℂ) c) ≤
      intrinsicEDist U x y := by
  apply intrinsicEDist_radius_lower U x y c R
  intro γ hγ
  exact path_exits_ball_of_local_components_ne U x y c R hx hy hne γ hγ

end

end Q32Legacy

#print axioms Q32Legacy.path_exits_ball_of_local_components_ne
#print axioms Q32Legacy.intrinsicEDist_lower_of_local_components_ne
