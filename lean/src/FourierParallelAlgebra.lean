import FourierParallelDefs

/-! The final finite algebra of Proposition 2.5, on the genuine Liouville L²
space. No analytic compactness or Fourier assumption is encoded here. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Recurrence and the actual endpoint self-pairings force every actual
holomorphic and antiholomorphic derivative mode to be zero. -/
theorem derivativeModes_zero_of_endpoint_pairings
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (P B : ℤ → PhaseL2 surface μ)
    (hrec : ∀ j : ℤ, P j + B (j + 2) = 0)
    (hpair : ∀ m : ℤ,
      firstLinearPairing surface μ (B m) (transverseMode surface μ P B m) = 0) :
    (∀ j : ℤ, P j = 0) ∧ (∀ j : ℤ, B j = 0) := by
  have hB : ∀ m : ℤ, B m = 0 := by
    intro m
    have hpm : P (m - 2) = -B m := by
      have hr := hrec (m - 2)
      have hi : m - 2 + 2 = m := by omega
      rw [hi] at hr
      exact add_eq_zero_iff_eq_neg.mp hr
    have ht : transverseMode surface μ P B m = (-2 * Complex.I) • B m := by
      unfold transverseMode
      rw [hpm]
      module
    have hp := hpair m
    rw [ht] at hp
    change inner ℂ ((-2 * Complex.I) • B m) (B m) = 0 at hp
    rw [inner_smul_left] at hp
    have hs : star (-2 * Complex.I) ≠ 0 := by
      exact star_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hs)
  refine ⟨?_, hB⟩
  intro j
  have hr := hrec j
  simpa only [hB (j + 2), add_zero] using hr

#print axioms derivativeModes_zero_of_endpoint_pairings

end Q32.FlatSurface.FourierParallel
