import Q32WeakLimitModeProof

/-!
True B-mode pairing representation.
Derivation: correct conjugate Wirtinger sign and true angular Fourier factor.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The conjugate Wirtinger coefficient uses the same real weak-derivative
identities, but requires the *opposite* angular multiplier and its own
integration-by-parts sign verification. -/
theorem chart_test_modeB_pairing_representation
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (m : ℤ) (v : PhaseL2 surface μ)
    (hv : v ∈ chartTestVectors surface μ) :
    ∃ ℓ : PhaseL2 surface μ → ℂ, Continuous ℓ ∧
      ∀ (f : DirectionBundle surface.regularFlat → ℂ)
        (hf : MemLp f 2 μ.liouville)
        (P B : ℤ → PhaseL2 surface μ),
        HasFourierWeakDerivatives surface μ f P B →
          firstLinearPairing surface μ v (B m) = ℓ (hf.toLp f) :=
  q32_modeB_from_signed_pairing surface μ (q32_signed_mode_functional surface μ) m v hv

#print axioms chart_test_modeB_pairing_representation
end Q32.FlatSurface.FourierParallel
