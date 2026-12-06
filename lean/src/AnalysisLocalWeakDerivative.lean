import Q32Mathlib
import AnalysisLocalSmoothDerivative

open MeasureTheory
open scoped ContDiff

namespace Q32

/-- Distributional derivative in a real direction, tested against real smooth compactly
supported functions. The integrals are complex Bochner integrals, without conjugation. -/
def HasPlaneWeakDeriv (v : ℂ) (f g : ℂ → ℂ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z : ℂ, ((fderiv ℝ φ z) v) • f z) = -(∫ z : ℂ, φ z • g z)

/-- Both sides of the definition are genuine integrals for locally integrable inputs. -/
theorem integrable_plane_test_smul (f : ℂ → ℂ) (hf : LocallyIntegrable f volume)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z => φ z • f z) volume :=
  hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc

theorem integrable_plane_test_deriv_smul (v : ℂ) (f : ℂ → ℂ)
    (hf : LocallyIntegrable f volume) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun z => (fderiv ℝ φ z) v • f z) volume := by
  apply hf.integrable_smul_left_of_hasCompactSupport _ (hφc.fderiv_apply ℝ v)
  exact ((hφ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const

/-- A classical continuously differentiable function has its actual weak derivative. -/
theorem hasPlaneWeakDeriv_of_contDiff (v : ℂ) (f : ℂ → ℂ)
    (hf : ContDiff ℝ 1 f) :
    HasPlaneWeakDeriv v f (fun z => (fderiv ℝ f z) v) := by
  have hcont : Continuous (fun z => (fderiv ℝ f z) v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfloc : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hgloc : LocallyIntegrable (fun z => (fderiv ℝ f z) v) volume := hcont.locallyIntegrable
  refine ⟨hfloc, hgloc, ?_⟩
  intro φ hφ hφc
  have h1 := integrable_plane_test_deriv_smul v f hfloc φ hφ hφc
  have h2 := integrable_plane_test_smul _ hgloc φ hφ hφc
  have h3 := integrable_plane_test_smul _ hfloc φ hφ hφc
  have hparts := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure ℂ)) (v := v) h1 h2 h3
    (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
  simpa using (congrArg Neg.neg hparts).symm

/-- A translated reflected kernel is a genuine test function. -/
theorem planeKernelScaled_test_smooth (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    ContDiff ℝ ∞ (fun y : ℂ => planeKernelScaled δ (z-y)) := by
  apply (planeKernelScaled_smooth δ hδ).comp
  fun_prop

theorem planeKernelScaled_test_compact (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    HasCompactSupport (fun y : ℂ => planeKernelScaled δ (z-y)) := by
  exact (planeKernelScaled_hasCompactSupport δ hδ).comp_homeomorph (Homeomorph.subLeft z)

theorem planeKernelScaled_test_fderiv (δ : ℝ) (hδ : 0 < δ) (z y v : ℂ) :
    (fderiv ℝ (fun y : ℂ => planeKernelScaled δ (z-y)) y) v =
      -(planeKernelDerivScaled δ v (z-y)) := by
  have hk := ((planeKernelScaled_smooth δ hδ).differentiable (by simp) (z-y)).hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => z-w) (-(ContinuousLinearMap.id ℝ ℂ)) y := by
    simpa using (hasFDerivAt_id y).const_sub z
  have h := hk.comp y hi
  simpa only [planeKernelDerivScaled, Function.comp_def, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, map_neg] using
      congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h.fderiv

/-- Every scalar derivative-kernel convolution slice is genuinely integrable for L² input. -/
theorem integrable_planeWeakDeriv_slice (δ : ℝ) (hδ : 0 < δ) (v : ℂ)
    (f : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ)) (z : ℂ) :
    Integrable (fun y => planeKernelDerivScaled δ v y • f (z-y)) volume := by
  simpa only [planeKernelDerivScaled, ContinuousLinearMap.smulRight_apply] using
    (integrable_planeSmoothDeriv_clm_slice δ hδ f hf z).apply_continuousLinearMap v

/-- After the actual measure-preserving reflection, both test integrands are also integrable.
The ordinary-kernel slice is provided by `integrable_planeSmooth_slice`. -/
theorem integrable_planeKernelScaled_test_slices (δ : ℝ) (hδ : 0 < δ) (v : ℂ)
    (f g : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ)) (z : ℂ) :
    Integrable (fun y => planeKernelDerivScaled δ v (z-y) • f y) volume ∧
    Integrable (fun y => planeKernelScaled δ (z-y) • g y) volume := by
  constructor
  · simpa only [sub_sub_cancel] using (integrable_planeWeakDeriv_slice δ hδ v f hf z).comp_sub_left z
  · simpa only [sub_sub_cancel] using (integrable_planeSmooth_slice δ hδ g hg z).comp_sub_left z

/-- The true weak derivative commutes with smoothing. The L² hypotheses make all slices
integrable; the integral identity itself even follows from the local integrability built into
`HasPlaneWeakDeriv`. -/
theorem planeSmoothDeriv_eq_planeSmooth_weak (δ : ℝ) (hδ : 0 < δ) (v : ℂ)
    (f g : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ)) (hweak : HasPlaneWeakDeriv v f g) (z : ℂ) :
    planeSmoothDeriv δ v f z = planeSmooth δ g z := by
  have hw := hweak.2.2 (fun y => planeKernelScaled δ (z-y))
    (planeKernelScaled_test_smooth δ hδ z) (planeKernelScaled_test_compact δ hδ z)
  simp_rw [planeKernelScaled_test_fderiv δ hδ z, neg_smul, integral_neg] at hw
  have hw' : (∫ y : ℂ, planeKernelDerivScaled δ v (z-y) • f y) =
      ∫ y : ℂ, planeKernelScaled δ (z-y) • g y := neg_inj.mp hw
  unfold planeSmoothDeriv planeSmooth
  rw [← integral_sub_left_eq_self (fun y : ℂ => planeKernelDerivScaled δ v y • f (z-y)) volume z,
    ← integral_sub_left_eq_self (fun y : ℂ => planeKernelScaled δ y • g (z-y)) volume z]
  simpa only [sub_sub_cancel] using hw'

/-- The equality concerns the actual Fréchet derivative of the smoothed input. -/
theorem fderiv_planeSmooth_eq_planeSmooth_weak (δ : ℝ) (hδ : 0 < δ) (v : ℂ)
    (f g : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ)) (hweak : HasPlaneWeakDeriv v f g) (z : ℂ) :
    (fderiv ℝ (planeSmooth δ f) z) v = planeSmooth δ g z := by
  rw [← planeSmoothDeriv_eq_fderiv δ hδ v f hf z]
  exact planeSmoothDeriv_eq_planeSmooth_weak δ hδ v f g hf hg hweak z

end Q32

#print axioms Q32.HasPlaneWeakDeriv
#print axioms Q32.integrable_plane_test_smul
#print axioms Q32.integrable_plane_test_deriv_smul
#print axioms Q32.hasPlaneWeakDeriv_of_contDiff
#print axioms Q32.planeKernelScaled_test_smooth
#print axioms Q32.planeKernelScaled_test_compact
#print axioms Q32.planeKernelScaled_test_fderiv
#print axioms Q32.integrable_planeWeakDeriv_slice
#print axioms Q32.integrable_planeKernelScaled_test_slices
#print axioms Q32.planeSmoothDeriv_eq_planeSmooth_weak
#print axioms Q32.fderiv_planeSmooth_eq_planeSmooth_weak
