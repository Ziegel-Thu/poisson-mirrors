import GeometryIntrinsicEDist

/-! Local comparison of intrinsic extended distance with the ambient distance. -/

open Set

namespace Q32Legacy

/-- A straight segment contained in the domain realizes the ambient distance. -/
theorem intrinsicEDist_eq_edist_of_segment_subset (U : Set ℂ) (x y : U)
    (hseg : segment ℝ (x : ℂ) (y : ℂ) ⊆ U) :
    intrinsicEDist U x y = edist (x : ℂ) (y : ℂ) := by
  apply le_antisymm _ (edist_le_intrinsicEDist U x y)
  have hpath : Set.range (Path.segment (x : ℂ) (y : ℂ)) ⊆ U := by
    simpa only [Path.range_segment] using hseg
  simpa only [pathELength_segment] using
    intrinsicEDist_le_pathELength U x y (Path.segment (x : ℂ) (y : ℂ)) hpath

/-- Points in a ball contained in the domain have ambient intrinsic distance. -/
theorem intrinsicEDist_eq_edist_of_ball_subset (U : Set ℂ) (c : ℂ) (r : ℝ)
    (hball : Metric.ball c r ⊆ U) (x y : U)
    (hx : (x : ℂ) ∈ Metric.ball c r) (hy : (y : ℂ) ∈ Metric.ball c r) :
    intrinsicEDist U x y = edist (x : ℂ) (y : ℂ) := by
  apply intrinsicEDist_eq_edist_of_segment_subset
  exact ((convex_ball c r).segment_subset hx hy).trans hball

/-- Around each point of an open domain, intrinsic and ambient distances agree. -/
theorem intrinsicEDist_locally_eq_edist {U : Set ℂ} (hU : IsOpen U) (x : U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ⊆ U ∧
      ∀ y z : U, (y : ℂ) ∈ Metric.ball (x : ℂ) r →
        (z : ℂ) ∈ Metric.ball (x : ℂ) r →
        intrinsicEDist U y z = edist (y : ℂ) (z : ℂ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (x : ℂ) x.property
  refine ⟨r, hr, hball, ?_⟩
  intro y z hy hz
  exact intrinsicEDist_eq_edist_of_ball_subset U (x : ℂ) r hball y z hy hz

end Q32Legacy

#print axioms Q32Legacy.intrinsicEDist_eq_edist_of_segment_subset
#print axioms Q32Legacy.intrinsicEDist_eq_edist_of_ball_subset
#print axioms Q32Legacy.intrinsicEDist_locally_eq_edist
