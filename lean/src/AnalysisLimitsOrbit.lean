import AnalysisLimitsAverage
import Q32Mathlib

open MeasureTheory

namespace Q32

/-- A continuous Banach-valued orbit is Bochner integrable on a compact time interval. -/
theorem continuous_orbit_integrableOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E) (hu : Continuous u) (a b : ℝ) :
    IntegrableOn u (Set.Icc a b) := by
  exact hu.continuousOn.integrableOn_compact isCompact_Icc

/-- Time reversal of a continuous L² pullback orbit is integrable on `[0,T]`. -/
theorem timeAverageL2_orbit_integrable
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (a : Lp ℂ 2 μ)
    (hcont : Continuous (fun t : ℝ =>
      Lp.compMeasurePreserving (Φ t) (hΦ t) a)) :
    IntegrableOn (fun t : ℝ =>
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a) (Set.Icc 0 T) := by
  exact continuous_orbit_integrableOn_Icc _ (hcont.comp continuous_neg) 0 T

/-- The average of a continuous L² pullback orbit is norm non-increasing. -/
theorem timeAverageL2_norm_le_of_continuous
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ)
    (hcont : Continuous (fun t : ℝ =>
      Lp.compMeasurePreserving (Φ t) (hΦ t) a)) :
    ‖timeAverageL2 μ Φ hΦ T a‖ ≤ ‖a‖ := by
  exact timeAverageL2_norm_le μ Φ hΦ T hT a
    (timeAverageL2_orbit_integrable μ Φ hΦ T a hcont)

/-- Averaging a continuous orbit contracts its error from an invariant vector. -/
theorem timeAverageL2_sub_invariant_le_of_continuous
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (hT : 0 < T) (a f : Lp ℂ 2 μ)
    (hcont : Continuous (fun t : ℝ =>
      Lp.compMeasurePreserving (Φ t) (hΦ t) a))
    (hf : ∀ t, Lp.compMeasurePreserving (Φ t) (hΦ t) f = f) :
    ‖timeAverageL2 μ Φ hΦ T a - f‖ ≤ ‖a - f‖ := by
  exact timeAverageL2_sub_invariant_le μ Φ hΦ T hT a f
    (timeAverageL2_orbit_integrable μ Φ hΦ T a hcont) hf

end Q32

#print axioms Q32.continuous_orbit_integrableOn_Icc
#print axioms Q32.timeAverageL2_orbit_integrable
#print axioms Q32.timeAverageL2_norm_le_of_continuous
#print axioms Q32.timeAverageL2_sub_invariant_le_of_continuous
