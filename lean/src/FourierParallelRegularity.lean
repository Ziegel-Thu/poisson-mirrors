import Q32SafeSmoothingAxes
import FourierParallelRegularityContract
import Lean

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

/-- Lemma `coeff`, including the uniformity needed when the second limit
reapplies it to bounded *locally* invariant approximants on the same `K`.
The second conjunct controls any representatives of the actual weak
derivative modes, not just an arbitrarily chosen family. -/
theorem bounded_local_invariant_coefficient_estimate
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (K : Set X) (hK : IsCompact K) :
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
          UniformCoefficientBound surface μ P B (C * H)) :=
  q32_original_regularity_from_radial_axes surface μ K hK (fun F =>
    q32_radialAxes_of_safeSmoothingAxes surface μ F K (q32_safeSmoothingAxes surface μ F K hK))

/-- A finite real essential bound is extracted from the actual L∞ premise. -/
theorem exists_nonneg_ae_norm_bound
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hf : MemLp f ∞ μ.liouville) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᵐ z ∂μ.liouville, ‖f z‖ ≤ H := by
  obtain ⟨H, hH⟩ :=
    eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (show eLpNormEssSup f μ.liouville < ⊤ from hf.2)
  refine ⟨(H : ℝ), H.coe_nonneg, ?_⟩
  filter_upwards [hH] with z hz
  exact_mod_cast hz

/-- The first application of the coefficient lemma. This wrapper is an
actual combination of its named uniform estimate and the given L∞ bound. -/
theorem bounded_local_invariant_has_derivativeModes
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville)
    (hK : BaseCompactSupport μ.liouville (phaseProj surface) f)
    (hlocal : HasLocalTransport surface f 0) :
    ∃ P B : ℤ → PhaseL2 surface μ,
      HasFourierWeakDerivatives surface μ f P B ∧
      ∃ C : ℝ, 0 ≤ C ∧ UniformCoefficientBound surface μ P B C := by
  obtain ⟨K, hcompact, hsupport⟩ := hK
  obtain ⟨H, hH, hbound⟩ := exists_nonneg_ae_norm_bound surface μ f hbdd
  obtain ⟨C, hC, hestimate⟩ :=
    bounded_local_invariant_coefficient_estimate surface μ K hcompact
  obtain ⟨⟨P, B, hder⟩, hbounded⟩ :=
    hestimate f H hbdd hH hbound hsupport hlocal
  exact ⟨P, B, hder, C * H, mul_nonneg hC hH, hbounded P B hder⟩

#print axioms exists_nonneg_ae_norm_bound
end Q32.FlatSurface.FourierParallel

#print axioms Q32.FlatSurface.FourierParallel.bounded_local_invariant_coefficient_estimate
#print axioms Q32.FlatSurface.FourierParallel.bounded_local_invariant_has_derivativeModes

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let expected ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.q32_original_coefficient_contract
  let verified ← mkConstWithFreshMVarLevels
    ``Q32.FlatSurface.FourierParallel.bounded_local_invariant_coefficient_estimate
  forallTelescope (← inferType expected) fun args _ => do
    unless (← isDefEq (mkAppN expected args) (← inferType (mkAppN verified args))) do
      throwError "Q32 coefficient regularity: original statement mismatch"
    logInfo "Replaced the original coefficient estimate proof with no change to its statement."
