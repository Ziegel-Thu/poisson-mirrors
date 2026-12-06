import Q32LocalizedProjectionSupport
import AnalysisLimitsCutoff

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Q32.FlatSurface.FourierParallel

/-- The annular compensation: a pointwise bound of size H/δ on a set
of quadratic mass gives a uniform L² bound. This is a bound on the
localized function, not a bound on its unsmoothed horizontal derivative. -/
theorem q32_annular_L2_norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (hE : MeasurableSet E) (f : Lp ℂ 2 μ)
    (δ H C : ℝ) (hδ : 0 < δ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hMass : μ E ≤ ENNReal.ofReal (C*δ^2))
    (hAmp : ∀ᵐ q ∂μ, q ∈ E → ‖f q‖ ≤ H/δ)
    (hSup : ∀ᵐ q ∂μ, q ∉ E → f q = 0) :
    ‖f‖ ≤ H*Real.sqrt C := by
  have hfin : μ E < ⊤ := hMass.trans_lt ENNReal.ofReal_lt_top
  let u : Lp ℂ 2 μ := indicatorConstLp 2 hE hfin.ne (H/δ : ℝ)
  have hComp : ‖f‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hAmp,hSup,indicatorConstLp_coeFn (p := (2:ℝ≥0∞))
      (hs := hE) (hμs := hfin.ne) (c := ((H/δ:ℝ):ℂ))] with x hA hS hU
    rw [show u x = _ from hU]
    by_cases hx : x ∈ E
    · simpa [hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hH,abs_of_pos hδ] using hA hx
    · simp [hx,hS hx]
  have hU : ‖u‖ = (H/δ)*Real.sqrt (μ E).toReal := by
    rw [show u = indicatorConstLp 2 hE hfin.ne ((H/δ:ℝ):ℂ) from rfl,
      norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hH,abs_of_pos hδ,
      measureReal_def,Real.sqrt_eq_rpow]
  have hM : (μ E).toReal ≤ C*δ^2 := by
    have hh := (ENNReal.toReal_le_toReal hfin.ne ENNReal.ofReal_ne_top).2 hMass
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*δ^2)] using hh
  calc
    ‖f‖ ≤ ‖u‖ := hComp
    _ = (H/δ)*Real.sqrt (μ E).toReal := hU
    _ ≤ (H/δ)*Real.sqrt (C*δ^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (div_nonneg hH hδ.le)
    _ = _ := by rw [Real.sqrt_mul hC,Real.sqrt_sq hδ.le]; field_simp [hδ.ne']

#print axioms q32_annular_L2_norm
end Q32.FlatSurface.FourierParallel
