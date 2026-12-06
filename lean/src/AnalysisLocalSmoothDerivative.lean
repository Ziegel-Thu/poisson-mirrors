import Q32Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import AnalysisLocalPlaneConvolution

open MeasureTheory
open scoped ContDiff Convolution

namespace Q32

/-- Directional derivative of the actual rescaled plane kernel. -/
noncomputable def planeKernelDerivScaled (δ : ℝ) (v z : ℂ) : ℝ :=
  (fderiv ℝ (planeKernelScaled δ) z) v

/-- Convolution of the directional derivative kernel with the input. -/
noncomputable def planeSmoothDeriv (δ : ℝ) (v : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ y : ℂ, planeKernelDerivScaled δ v y • f (z-y)

/-- Every operator-valued derivative slice is genuinely Bochner integrable. -/
theorem integrable_planeSmoothDeriv_clm_slice (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) (z : ℂ) :
    Integrable (fun y : ℂ => (fderiv ℝ (planeKernelScaled δ) y).smulRight (f (z-y))) volume := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have h : Integrable (fun y : ℂ => L.precompL ℂ (fderiv ℝ (planeKernelScaled δ) y)
      (f (z-y))) volume :=
    ((planeKernelScaled_hasCompactSupport δ hδ).fderiv ℝ).convolutionExists_left
      (L.precompL ℂ)
      (((planeKernelScaled_smooth δ hδ).of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv
        (by simp))
      (hf.locallyIntegrable (by norm_num)) z
  have heq : (fun y : ℂ => L.precompL ℂ (fderiv ℝ (planeKernelScaled δ) y) (f (z-y))) =
      (fun y : ℂ => (fderiv ℝ (planeKernelScaled δ) y).smulRight (f (z-y))) := by
    funext y
    ext v
    rfl
  rw [heq] at h
  exact h

/-- Smoothing an L² input is genuinely smooth of every finite order. -/
theorem contDiff_planeSmooth (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) : ContDiff ℝ ∞ (planeSmooth δ f) := by
  rw [planeSmooth_eq_planeConvolution, planeConvolution_eq_convolution]
  exact (planeKernelScaled_hasCompactSupport δ hδ).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (planeKernelScaled_smooth δ hδ)
    (hf.locallyIntegrable (by norm_num))

/-- The actual real Fréchet derivative is the operator-valued convolution. -/
theorem hasFDerivAt_planeSmooth (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) (z : ℂ) :
  HasFDerivAt (planeSmooth δ f)
    (∫ y : ℂ, (fderiv ℝ (planeKernelScaled δ) y).smulRight (f (z-y))) z := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have heq : (convolution (fderiv ℝ (planeKernelScaled δ)) f (L.precompL ℂ) volume) z =
      ∫ y : ℂ, (fderiv ℝ (planeKernelScaled δ) y).smulRight (f (z-y)) := by
    apply integral_congr_ae
    filter_upwards with y
    ext v
    rfl
  rw [← heq, planeSmooth_eq_planeConvolution, planeConvolution_eq_convolution]
  exact (planeKernelScaled_hasCompactSupport δ hδ).hasFDerivAt_convolution_left L
    ((planeKernelScaled_smooth δ hδ).of_le (show (1 : ℕ∞) ≤ ∞ by simp))
    (hf.locallyIntegrable (by norm_num)) z

/-- Evaluation of that derivative agrees with scalar-kernel convolution. -/
theorem planeSmoothDeriv_eq_fderiv (δ : ℝ) (hδ : 0 < δ) (v : ℂ)
    (f : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ)) (z : ℂ) :
  planeSmoothDeriv δ v f z = (fderiv ℝ (planeSmooth δ f) z) v := by
  rw [(hasFDerivAt_planeSmooth δ hδ f hf z).fderiv,
    ContinuousLinearMap.integral_apply (integrable_planeSmoothDeriv_clm_slice δ hδ f hf z) v]
  rfl

/-- Differentiating the planar dilation introduces one additional inverse scale. -/
theorem planeKernelDerivScaled_eq (δ : ℝ) (hδ : 0 < δ) (v z : ℂ) :
  planeKernelDerivScaled δ v z =
    (δ⁻¹)^3 * (fderiv ℝ planeKernel (δ⁻¹ • z)) v := by
  have hd : DifferentiableAt ℝ (fun z : ℂ => planeKernel (δ⁻¹ • z)) z :=
    (planeKernel_smooth.differentiable (by simp)).differentiableAt.comp z (by fun_prop)
  change (fderiv ℝ (fun x : ℂ => (δ⁻¹)^2 * planeKernel (δ⁻¹ • x)) z) v = _
  rw [fderiv_const_mul hd, fderiv_comp_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

end Q32
