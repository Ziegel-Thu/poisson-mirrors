import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Complex.Basic

/-!
# The measure-theoretic child of compact-base support

This statement only needs an almost-everywhere finite-measure carrier.  Its
geometric application must still prove that the actual completed-base compact
set has finite Liouville mass; no such fact is assumed about a cone surface.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

/-- An essentially bounded function with an almost-everywhere finite-measure
carrier is square integrable.  No pointwise support or continuity is required. -/
theorem memLp_two_of_memLp_top_ae_zero_off
    {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℂ} {E : Set α}
    (hf : MemLp f ∞ ν)
    (hE : MeasurableSet E) (hEfin : ν E < ⊤)
    (hzero : ∀ᵐ x ∂ν, x ∉ E → f x = 0) :
    MemLp f 2 ν := by
  classical
  letI : IsFiniteMeasure (ν.restrict E) := isFiniteMeasure_restrict.mpr hEfin.ne
  have hrestricted : MemLp f 2 (ν.restrict E) :=
    (hf.restrict E).mono_exponent le_top
  have hindicator : MemLp (E.indicator f) 2 ν :=
    (memLp_indicator_iff_restrict hE).2 hrestricted
  apply hindicator.ae_eq
  filter_upwards [hzero] with x hx
  by_cases hxE : x ∈ E
  · simp [hxE]
  · simp [hxE, hx hxE]

#check @memLp_two_of_memLp_top_ae_zero_off
#print axioms memLp_two_of_memLp_top_ae_zero_off

end Q32.FlatSurface
