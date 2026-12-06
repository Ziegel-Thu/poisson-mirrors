import Q32CoefficientActualFrontier
import Q32ActualStokes

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel
variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_original_regularity_from_fixed_scale (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (K : Set X) (hK : IsCompact K)
    (hFields : ∀ F : RegularGeodesicFlow surface μ, Q32ActualCutoffFieldsLeaf surface μ F K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : DirectionBundle surface.regularFlat → ℂ) (H : ℝ),
        MemLp g ∞ μ.liouville → 0 ≤ H →
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) →
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → g z = 0) →
        HasLocalTransport surface g 0 →
        (∃ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B) ∧
        (∀ P B : ℤ → PhaseL2 surface μ, HasFourierWeakDerivatives surface μ g P B →
          UniformCoefficientBound surface μ P B (C*H)) :=
  q32_original_regularity_from_actual_frontier surface μ K hK hFields
    (q32_compact_support_stokes surface μ)

#print axioms q32_original_regularity_from_fixed_scale
end Q32.FlatSurface.FourierParallel

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_coefficient_contract
  let candidate ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_regularity_from_fixed_scale
  forallTelescope (← inferType old) fun args _ => do
    let originalResult := mkAppN old args
    forallTelescope (← inferType (mkAppN candidate args)) fun leaves result => do
      unless leaves.size == 1 do throwError "Expected only the actual fixed-scale derivative leaf."
      unless (← isDefEq originalResult result) do throwError "Q32 original type mismatch."
      logInfo "The exact original statement follows from fixed-scale derivative fields of the explicit radial approximant (compact-support Stokes has been proved)."
