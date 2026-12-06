import Q32Mathlib

open MeasureTheory

namespace Q32

noncomputable def cutoffL2
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator (fun x => f x))

theorem cutoffL2_coeFn
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    (cutoffL2 μ s hs f : α → ℂ) =ᵐ[μ] s.indicator (fun x => f x) := by
  unfold cutoffL2
  apply MemLp.coeFn_toLp

theorem cutoffL2_norm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ‖cutoffL2 μ s hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoffL2_coeFn μ s hs f] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

theorem cutoffL2_sub_norm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℂ 2 μ)
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ H)
    (hbad : μ sᶜ < ⊤) :
    ‖cutoffL2 μ s hs f - f‖ ≤ H * Real.sqrt ((μ sᶜ).toReal) := by
  let g : Lp ℂ 2 μ := indicatorConstLp 2 hs.compl hbad.ne (H : ℂ)
  have hcompare : ‖cutoffL2 μ s hs f - f‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (cutoffL2 μ s hs f) f,
      cutoffL2_coeFn μ s hs f,
      (indicatorConstLp_coeFn (p := 2) (hs := hs.compl) (hμs := hbad.ne)
        (c := (H : ℂ))), hbound] with x hsub hcut hg hf
    change (cutoffL2 μ s hs f - f) x = _ at hsub
    change g x = _ at hg
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hcut, hg]
    by_cases hx : x ∈ s
    · simp [hx]
    · simpa [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH] using hf
  calc
    ‖cutoffL2 μ s hs f - f‖ ≤ ‖g‖ := hcompare
    _ = H * Real.sqrt ((μ sᶜ).toReal) := by
      rw [show g = indicatorConstLp 2 hs.compl hbad.ne (H : ℂ) from rfl,
        norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH,
        measureReal_def, Real.sqrt_eq_rpow]

theorem cutoffL2_norm_le_of_norm_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℂ 2 μ)
    (F : ℝ) (hF : ‖f‖ ≤ F) :
    ‖cutoffL2 μ s hs f‖ ≤ F :=
  (cutoffL2_norm_le μ s hs f).trans hF

theorem cutoffL2_sub_norm_le_of_measure_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℂ 2 μ)
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ H)
    (M : ℝ) (hM : 0 ≤ M) (hbad : μ sᶜ ≤ ENNReal.ofReal M) :
    ‖cutoffL2 μ s hs f - f‖ ≤ H * Real.sqrt M := by
  have hfinite : μ sᶜ < ⊤ := lt_of_le_of_lt hbad ENNReal.ofReal_lt_top
  have hreal : (μ sᶜ).toReal ≤ M := by
    have h := (ENNReal.toReal_le_toReal hfinite.ne ENNReal.ofReal_ne_top).2 hbad
    simpa [ENNReal.toReal_ofReal hM] using h
  exact (cutoffL2_sub_norm_le μ s hs f H hH hbound hfinite).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreal) hH)

end Q32

#print axioms Q32.cutoffL2
#print axioms Q32.cutoffL2_coeFn
#print axioms Q32.cutoffL2_norm_le
#print axioms Q32.cutoffL2_sub_norm_le
#print axioms Q32.cutoffL2_norm_le_of_norm_le
#print axioms Q32.cutoffL2_sub_norm_le_of_measure_le
