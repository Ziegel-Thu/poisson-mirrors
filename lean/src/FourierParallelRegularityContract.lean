import FourierParallelDefs

/-! The manuscript's coefficient-gradient lemma, with its uniformity made
explicit. The constant is selected for a fixed completed-base compact set
before the bounded local invariant is selected. It controls each coefficient,
and makes no assertion that the family of gradient energies is summable. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32_original_coefficient_contract
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (K : Set X) (_hK : IsCompact K) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
        MemLp g ∞ μ.liouville → 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
        HasLocalTransport surface g 0 →
        (∃ P B : ℤ → PhaseL2 surface μ,
          HasFourierWeakDerivatives surface μ g P B) ∧
        (∀ P B : ℤ → PhaseL2 surface μ,
          HasFourierWeakDerivatives surface μ g P B →
          UniformCoefficientBound surface μ P B (C * H))

end Q32.FlatSurface.FourierParallel
