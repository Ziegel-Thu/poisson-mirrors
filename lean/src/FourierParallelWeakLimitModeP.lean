import Q32WeakLimitModeProof

/-!
True P-mode weak-derivative pairing representation.
Derivation: integration by parts in the genuine chart, with true angular Fourier factor.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- For one genuine compact chart test, pairing with the actual
`P (m-2)` coefficient is a CONTINUOUS scalar function of the source L²
vector.  Its proof has to integrate the chart weak-derivative equation by
parts, then use the actual Liouville chart measure and the angular Fourier
factor.  It is not an assumption about an arbitrary formal derivative. -/
theorem chart_test_modeP_pairing_representation
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (m : ℤ) (v : PhaseL2 surface μ)
    (hv : v ∈ chartTestVectors surface μ) :
    ∃ ℓ : PhaseL2 surface μ → ℂ, Continuous ℓ ∧
      ∀ (f : DirectionBundle surface.regularFlat → ℂ)
        (hf : MemLp f 2 μ.liouville)
        (P B : ℤ → PhaseL2 surface μ),
        HasFourierWeakDerivatives surface μ f P B →
          firstLinearPairing surface μ v (P (m - 2)) = ℓ (hf.toLp f) :=
  q32_modeP_from_signed_pairing surface μ (q32_signed_mode_functional surface μ) m v hv

#print axioms chart_test_modeP_pairing_representation
end Q32.FlatSurface.FourierParallel
