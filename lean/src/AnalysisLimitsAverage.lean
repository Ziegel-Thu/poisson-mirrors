import Q32Mathlib

open MeasureTheory

namespace Q32

/-- The Bochner average of the pullbacks of an L² function on `[0,T]`. -/
noncomputable def timeAverageL2
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (a : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  T⁻¹ • ∫ t in Set.Icc (0 : ℝ) T,
    Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a

/-- A time average of measure-preserving pullbacks is norm non-increasing. -/
theorem timeAverageL2_norm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ)
    (ha : IntegrableOn (fun t =>
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a) (Set.Icc 0 T)) :
    ‖timeAverageL2 μ Φ hΦ T a‖ ≤ ‖a‖ := by
  have hi : ‖∫ t in Set.Icc (0 : ℝ) T,
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a‖ ≤ ‖a‖ * T := by
    calc
      _ ≤ ∫ t in Set.Icc (0 : ℝ) T,
          ‖Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Icc (0 : ℝ) T, ‖a‖ :=
        integral_mono_ae ha.norm (integrable_const _) (Filter.Eventually.of_forall fun t => by simp)
      _ = ‖a‖ * T := by
        simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal, hT.le, mul_comm]
  calc
    ‖timeAverageL2 μ Φ hΦ T a‖ =
        T⁻¹ * ‖∫ t in Set.Icc (0 : ℝ) T,
          Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a‖ := by
      simp only [timeAverageL2, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hT.le)]
    _ ≤ T⁻¹ * (‖a‖ * T) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hT.le)
    _ = ‖a‖ := by field_simp

/-- Averaging contracts the error from any invariant L² function. -/
theorem timeAverageL2_sub_invariant_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (hT : 0 < T) (a f : Lp ℂ 2 μ)
    (ha : IntegrableOn (fun t =>
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a) (Set.Icc 0 T))
    (hf : ∀ t, Lp.compMeasurePreserving (Φ t) (hΦ t) f = f) :
    ‖timeAverageL2 μ Φ hΦ T a - f‖ ≤ ‖a - f‖ := by
  have hc : IntegrableOn (fun _ : ℝ => f) (Set.Icc 0 T) := integrable_const f
  have hd : IntegrableOn (fun t =>
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) (a - f)) (Set.Icc 0 T) := by
    have heq : (fun t => Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) (a - f)) =
        (fun t => Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a) -
          (fun _ : ℝ => f) := by
      funext t
      simp only [Pi.sub_apply, map_sub, hf]
    rw [heq]
    exact ha.sub hc
  have hconst : (∫ _ in Set.Icc (0 : ℝ) T, f) = T • f := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal, hT.le]
  have havg : timeAverageL2 μ Φ hΦ T (a - f) = timeAverageL2 μ Φ hΦ T a - f := by
    unfold timeAverageL2
    simp only [map_sub, hf]
    rw [integral_sub ha hc, hconst, smul_sub, smul_smul]
    simp [hT.ne']
  rw [← havg]
  exact timeAverageL2_norm_le μ Φ hΦ T hT (a - f) hd

/-- This estimates the endpoint expression; it does not assert a generator formula. -/
theorem timeAverageL2_endpoint_norm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (T : ℝ) (hT : 0 < T) (a : Lp ℂ 2 μ) :
    ‖T⁻¹ • (a - Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a)‖ ≤
      2 * ‖a‖ / T := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hT.le)]
  calc
    T⁻¹ * ‖a - Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a‖ ≤
        T⁻¹ * (‖a‖ + ‖Lp.compMeasurePreserving (Φ (-T)) (hΦ (-T)) a‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hT.le)
    _ = 2 * ‖a‖ / T := by
      simp only [Lp.norm_compMeasurePreserving, div_eq_mul_inv]
      ring

end Q32

#print axioms Q32.timeAverageL2
#print axioms Q32.timeAverageL2_norm_le
#print axioms Q32.timeAverageL2_sub_invariant_le
#print axioms Q32.timeAverageL2_endpoint_norm_le
