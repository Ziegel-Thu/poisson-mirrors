import Q32FirstLimitChartFrontier
import Q32WeakCoefficientsFromAxes

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]


/-- Only the transverse weak equation for genuine fixed-scale smoothing
must still be supplied; the longitudinal weak equation follows from its
already constructed generator. -/
def Q32FixedScaleTransverseLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (δ : ℝ) (a : PhaseL2 surface μ), 0 < δ → Q32SafeSmoothingCover surface μ δ a →
    HasLocalTransverseTransport surface (positionSmoothing surface μ F δ a)
      (q32TransverseSmooth surface μ F δ a)

theorem q32_fixedScaleWeakCoefficients_of_transverse (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (h : Q32FixedScaleTransverseLeaf surface μ F) : Q32FixedScaleWeakCoefficientLeaf surface μ F := by
  intro δ a Xh hδ hcover hx
  exact q32_weakCoefficients_of_two_axes surface μ _ _ _
    (strongDerivative_hasLocalTransport surface μ F _ _ hx) (h δ a hδ hcover)

#print axioms q32_fixedScaleWeakCoefficients_of_transverse

theorem q32_first_limit_of_transverse_and_mode_agreement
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
    (transverse : Q32FixedScaleTransverseLeaf surface μ F)
    (modeKernelAgreement : Q32FixedScaleModeKernelAgreementLeaf surface μ F) :
        ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s →
      ∃ g : PhaseL2 surface μ, ∃ Pg Bg : ℤ → PhaseL2 surface μ,
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) ∧
        HasLocalTransport surface g 0 ∧
        ‖g - hf.toLp f‖ ≤ A * Real.sqrt s ∧
        HasFourierWeakDerivatives surface μ g Pg Bg ∧
        (‖Pg (m - 2)‖ ≤ A / Real.sqrt s ∧ ‖Bg m‖ ≤ A / Real.sqrt s) ∧
        firstLinearPairing surface μ (B m) (transverseMode surface μ Pg Bg m) = 0 := by
  exact q32_first_limit_of_fixed_scale_chart_calculus surface μ F f hbdd hf hinv K hK hsupport
    H hH hnorm P B hder hbound hrec m
    (q32_fixedScaleWeakCoefficients_of_transverse surface μ F transverse) modeKernelAgreement

#print axioms q32_first_limit_of_transverse_and_mode_agreement
end Q32.FlatSurface.FourierParallel
