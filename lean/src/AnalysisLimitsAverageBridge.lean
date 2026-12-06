import AnalysisLimitsAverage
import AnalysisLimitsAverageGenerator
import AnalysisLimitsKoopman
import Q32Mathlib

open MeasureTheory

namespace Q32

section AverageBridge
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) (Φ : ℝ → α → α)
variable (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
variable (hzero : ∀ x, Φ 0 x = x)
variable (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
include μ Φ hΦ hzero hadd

/-- The two negative-time Bochner averages coincide for every real time,
without any continuity or integrability hypothesis. -/
theorem groupTimeAverage_koopman_eq_timeAverageL2
    (T : ℝ) (a : Lp ℂ 2 μ) :
    groupTimeAverage (koopmanL2Equiv μ Φ hΦ hzero hadd) T a =
      timeAverageL2 μ Φ hΦ T a := by
  simp only [groupTimeAverage, timeAverageL2, koopmanL2Equiv_apply]

variable (hcont : ∀ b : Lp ℂ 2 μ, Continuous (fun t : ℝ =>
  Lp.compMeasurePreserving (Φ t) (hΦ t) b))
include hcont

/-- The actual pullback orbit of an average has the two-sided derivative. -/
theorem timeAverageL2_hasDerivAt
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ) :
    HasDerivAt (fun h : ℝ =>
      Lp.compMeasurePreserving (Φ h) (hΦ h) (timeAverageL2 μ Φ hΦ T a))
      (T⁻¹ • (a - Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a)) 0 := by
  have hz : ∀ v : Lp ℂ 2 μ, koopmanL2Equiv μ Φ hΦ hzero hadd 0 v = v := by
    intro v
    rw [koopmanL2Equiv_zero]
    rfl
  have hc : ∀ v : Lp ℂ 2 μ,
      Continuous (fun t : ℝ => koopmanL2Equiv μ Φ hΦ hzero hadd t v) := by
    intro v
    simpa only [koopmanL2Equiv_apply] using hcont v
  have hd := groupTimeAverage_hasDerivAt
    (koopmanL2Equiv μ Φ hΦ hzero hadd) hz
    (koopmanL2Equiv_add_apply μ Φ hΦ hzero hadd) hc T hT a
  simpa only [groupTimeAverage_koopman_eq_timeAverageL2, koopmanL2Equiv_apply] using hd

/-- The average belongs to the genuine differentiability domain. -/
theorem timeAverageL2_mem_generatorDom
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ) :
    timeAverageL2 μ Φ hΦ T a ∈
      strongGeneratorDom (koopmanL2Equiv μ Φ hΦ hzero hadd) := by
  change DifferentiableAt ℝ (fun t : ℝ =>
    koopmanL2Equiv μ Φ hΦ hzero hadd t (timeAverageL2 μ Φ hΦ T a)) 0
  simpa only [koopmanL2Equiv_apply] using
    (timeAverageL2_hasDerivAt μ Φ hΦ hzero hadd hcont T hT a).differentiableAt

/-- The strong generator value is the normalized difference of endpoints. -/
theorem strongGenerator_timeAverageL2
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ)
    (hdom : timeAverageL2 μ Φ hΦ T a ∈
      strongGeneratorDom (koopmanL2Equiv μ Φ hΦ hzero hadd)) :
    strongGenerator (koopmanL2Equiv μ Φ hΦ hzero hadd)
      ⟨timeAverageL2 μ Φ hΦ T a, hdom⟩ =
      T⁻¹ • (a - Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a) := by
  have hz : ∀ v : Lp ℂ 2 μ, koopmanL2Equiv μ Φ hΦ hzero hadd 0 v = v := by
    intro v
    rw [koopmanL2Equiv_zero]
    rfl
  have hc : ∀ v : Lp ℂ 2 μ,
      Continuous (fun t : ℝ => koopmanL2Equiv μ Φ hΦ hzero hadd t v) := by
    intro v
    simpa only [koopmanL2Equiv_apply] using hcont v
  have hdom' : groupTimeAverage (koopmanL2Equiv μ Φ hΦ hzero hadd) T a ∈
      strongGeneratorDom (koopmanL2Equiv μ Φ hΦ hzero hadd) := by
    rw [groupTimeAverage_koopman_eq_timeAverageL2]
    exact hdom
  have he := strongGenerator_groupTimeAverage
    (koopmanL2Equiv μ Φ hΦ hzero hadd) hz
    (koopmanL2Equiv_add_apply μ Φ hΦ hzero hadd) hc T hT a hdom'
  simpa only [groupTimeAverage_koopman_eq_timeAverageL2, koopmanL2Equiv_apply] using he

/-- The generator norm is controlled by the previously proved endpoint bound. -/
theorem strongGenerator_timeAverageL2_norm_le
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ)
    (hdom : timeAverageL2 μ Φ hΦ T a ∈
      strongGeneratorDom (koopmanL2Equiv μ Φ hΦ hzero hadd)) :
    ‖strongGenerator (koopmanL2Equiv μ Φ hΦ hzero hadd)
      ⟨timeAverageL2 μ Φ hΦ T a, hdom⟩‖ ≤ 2 * ‖a‖ / T := by
  rw [strongGenerator_timeAverageL2 μ Φ hΦ hzero hadd hcont T hT a hdom]
  exact timeAverageL2_endpoint_norm_le μ Φ hΦ T hT a

/-- A further uniform norm bound yields the corresponding generator bound. -/
theorem strongGenerator_timeAverageL2_norm_le_of_norm_le
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ)
    (hdom : timeAverageL2 μ Φ hΦ T a ∈
      strongGeneratorDom (koopmanL2Equiv μ Φ hΦ hzero hadd))
    (F : ℝ) (hF : ‖a‖ ≤ F) :
    ‖strongGenerator (koopmanL2Equiv μ Φ hΦ hzero hadd)
      ⟨timeAverageL2 μ Φ hΦ T a, hdom⟩‖ ≤ 2 * F / T := by
  exact (strongGenerator_timeAverageL2_norm_le μ Φ hΦ hzero hadd hcont T hT a hdom).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num)) hT.le)

end AverageBridge

-- Concrete identity-flow instance on arbitrary measure spaces, with no finite
-- measure premise; continuity is proved from the actual pullback.
example {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ) :
    timeAverageL2 μ (fun _ x => x) (fun _ => MeasurePreserving.id μ) T a ∈
      strongGeneratorDom (koopmanL2Equiv μ (fun _ x => x)
        (fun _ => MeasurePreserving.id μ) (fun _ => rfl) (fun _ _ _ => rfl)) := by
  apply timeAverageL2_mem_generatorDom μ (fun _ x => x)
    (fun _ => MeasurePreserving.id μ) (fun _ => rfl) (fun _ _ _ => rfl)
  · intro b
    exact continuous_const
  · exact hT

end Q32

#print axioms Q32.groupTimeAverage_koopman_eq_timeAverageL2
#print axioms Q32.timeAverageL2_hasDerivAt
#print axioms Q32.timeAverageL2_mem_generatorDom
#print axioms Q32.strongGenerator_timeAverageL2
#print axioms Q32.strongGenerator_timeAverageL2_norm_le
#print axioms Q32.strongGenerator_timeAverageL2_norm_le_of_norm_le
