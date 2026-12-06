import Q32FirstLimitLongitudinalFrontier
import Q32LongitudinalSmoothingGraph

/-! The verified fixed-s first limit in Proposition 2.5.
The proof uses the original all-time flow, exact position kernels, mode
energy, and fixed-s weak extraction. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Steps 1–4: for each fixed s, the weak limit of the smoothed genuine
good-orbit averages preserves the same bound and completed-base support,
has the exact local transport equation, and has zero endpoint pairing.
Only the two relevant modes have the displayed first-extraction bound,
which may deteriorate as s tends to zero. The full derivative family can
be obtained from the coefficient lemma applied to g, and its two relevant
members identified by uniqueness of the actual local weak derivatives. -/
theorem good_average_smoothing_first_limit
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville) (hf : MemLp f 2 μ.liouville)
    (hinv : FlowInvariant F f)
    (K : Set X) (hK : IsCompact K)
    (hsupport : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → f z = 0)
    (H : ℝ) (hH : 0 ≤ H) (hnorm : ∀ᵐ z ∂μ.liouville, ‖f z‖ ≤ H)
    (P B : ℤ → PhaseL2 surface μ)
    (hder : HasFourierWeakDerivatives surface μ f P B)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ UniformCoefficientBound surface μ P B C)
    (hrec : ∀ j : ℤ, P j + B (j + 2) = 0) (m : ℤ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s →
      ∃ g : PhaseL2 surface μ, ∃ Pg Bg : ℤ → PhaseL2 surface μ,
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) ∧
        HasLocalTransport surface g 0 ∧
        ‖g - hf.toLp f‖ ≤ A * Real.sqrt s ∧
        HasFourierWeakDerivatives surface μ g Pg Bg ∧
        (‖Pg (m - 2)‖ ≤ A / Real.sqrt s ∧ ‖Bg m‖ ≤ A / Real.sqrt s) ∧
        firstLinearPairing surface μ (B m) (transverseMode surface μ Pg Bg m) = 0 := by
  exact q32_first_limit_of_longitudinal surface μ F f hbdd hf hinv K hK hsupport
    H hH hnorm P B hder hbound hrec m (q32_longitudinalSmoothingGraph surface μ F)

#print axioms good_average_smoothing_first_limit

end Q32.FlatSurface.FourierParallel
