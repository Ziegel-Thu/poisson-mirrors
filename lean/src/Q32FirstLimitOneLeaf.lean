import Q32FirstLimitTwoLeaves
import Q32FirstLimitIntegrated
import Q32SmoothedChartIncrement

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]


theorem q32_localIncrement_of_weakTransport (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) :
    Q32LocalIncrementLeaf surface μ F :=
  q32_localIncrement_of_two_leaves surface μ F
    (q32_shortChartIncrement_of_smoothing surface μ F
      (q32_chartPathBuffer surface μ F) (q32_smoothedChartIncrement surface μ F))
    (q32_orbitTimeIntegrability surface μ F)

#print axioms q32_localIncrement_of_weakTransport

theorem q32_first_limit_of_scales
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
    (hrec : ∀ j : ℤ, P j + B (j + 2) = 0) (m : ℤ)
    (scales : Q32ScaleConstructionLeaf surface μ F (hf.toLp f) (B m) K H m) :
        ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s →
      ∃ g : PhaseL2 surface μ, ∃ Pg Bg : ℤ → PhaseL2 surface μ,
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) ∧
        HasLocalTransport surface g 0 ∧
        ‖g - hf.toLp f‖ ≤ A * Real.sqrt s ∧
        HasFourierWeakDerivatives surface μ g Pg Bg ∧
        (‖Pg (m - 2)‖ ≤ A / Real.sqrt s ∧ ‖Bg m‖ ≤ A / Real.sqrt s) ∧
        firstLinearPairing surface μ (B m) (transverseMode surface μ Pg Bg m) = 0 := by
  exact q32_first_limit_of_increment_and_scales surface μ F f hbdd hf hinv K hK hsupport
    H hH hnorm P B hder hbound hrec m (q32_localIncrement_of_weakTransport surface μ F) scales

#print axioms q32_first_limit_of_scales
end Q32.FlatSurface.FourierParallel
