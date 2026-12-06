import AnalysisLocalWirtinger

/-!
# Compactly supported plane Wirtinger energy

The domain is the real vector space `ℂ`, equipped with its standard `volume`.
These are strong smooth plane results, not a weak Sobolev or surface theorem.
-/

open MeasureTheory
open Complex
open scoped ContDiff

namespace Q32

private noncomputable def pd (v : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z) v

private theorem pd_smooth (v : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pd v f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem pd_compact (v : ℂ) {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (pd v f) := hf.fderiv_apply ℝ v

private theorem mixed_pd (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (v w z : ℂ) :
    pd v (pd w f) z = pd w (pd v f) z := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : Differentiable ℝ (fderiv ℝ f) := hdf.differentiable (by simp)
  have hz : ContDiffAt ℝ ∞ f z := hf.contDiffAt
  have hs := (hz.isSymmSndFDerivAt (by
    have h : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
    simpa [minSmoothness] using h)).eq v w
  change (fderiv ℝ (fun x => (fderiv ℝ f x) w) z) v =
    (fderiv ℝ (fun x => (fderiv ℝ f x) v) z) w
  simpa [fderiv_clm_apply (hd z) (differentiableAt_const _)] using hs

/-- The real skew form is the imaginary part of `conj u * v`. -/
private noncomputable def crossB : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.reCLM Complex.imCLM -
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp Complex.imCLM Complex.reCLM

private theorem crossB_apply (u v : ℂ) : crossB u v = u.re * v.im - u.im * v.re := by
  simp [crossB]

private theorem crossB_swap (u v : ℂ) : crossB u v = -crossB v u := by
  simp only [crossB_apply]; ring

private theorem crossB_integrable {u v : ℂ → ℂ}
    (hu : Continuous u) (hv : Continuous v) (hcu : HasCompactSupport u) :
    Integrable (fun z => crossB (u z) (v z)) := by
  have hr : HasCompactSupport (fun z => (u z).re) := by
    simpa only [Function.comp_def] using hcu.comp_left Complex.zero_re
  have hi : HasCompactSupport (fun z => (u z).im) := by
    simpa only [Function.comp_def] using hcu.comp_left Complex.zero_im
  have hc : Continuous (fun z => crossB (u z) (v z)) := by
    simp only [crossB_apply]
    exact (Complex.continuous_re.comp hu |>.mul (Complex.continuous_im.comp hv)).sub
      ((Complex.continuous_im.comp hu).mul (Complex.continuous_re.comp hv))
  have hk : HasCompactSupport (fun z => crossB (u z) (v z)) := by
    simp only [crossB_apply]
    change HasCompactSupport (((fun z => (u z).re) * (fun z => (v z).im)) -
      ((fun z => (u z).im) * (fun z => (v z).re)))
    exact (hr.mul_right (f' := fun z => (v z).im)).sub
      (hi.mul_right (f' := fun z => (v z).re))
  exact hc.integrable_of_hasCompactSupport hk

private theorem crossB_ibp {f g : ℂ → ℂ} (v : ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) :
    (∫ z, crossB (f z) (pd v g z)) =
      -∫ z, crossB (pd v f z) (g z) := by
  apply integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := crossB)
  · exact crossB_integrable (pd_smooth v hf).continuous hg.continuous (pd_compact v hcf)
  · exact crossB_integrable hf.continuous (pd_smooth v hg).continuous hcf
  · exact crossB_integrable hf.continuous hg.continuous hcf
  · exact fun z _ => (hf.differentiable (by simp)) z
  · exact fun z _ => (hg.differentiable (by simp)) z

private theorem norm_sq_integrable {g : ℂ → ℂ} (hg : Continuous g)
    (hcg : HasCompactSupport g) : Integrable (fun z => ‖g z‖ ^ 2) := by
  apply Continuous.integrable_of_hasCompactSupport (hg.norm.pow 2)
  simp only [pow_two]
  change HasCompactSupport ((fun z => ‖g z‖) * (fun z => ‖g z‖))
  exact hcg.norm.mul_right

private theorem partial_continuous (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) :
    Continuous (strongPartial f) ∧ Continuous (strongPartialBar f) := by
  have hx := (pd_smooth 1 hf).continuous
  have hy := (pd_smooth I hf).continuous
  constructor
  · change Continuous (fun z => (pd 1 f z - I * pd I f z) / 2)
    exact (hx.sub (continuous_const.mul hy)).div_const 2
  · change Continuous (fun z => (pd 1 f z + I * pd I f z) / 2)
    exact (hx.add (continuous_const.mul hy)).div_const 2

private theorem partial_compact (f : ℂ → ℂ) (hcomp : HasCompactSupport f) :
    HasCompactSupport (strongPartial f) ∧ HasCompactSupport (strongPartialBar f) := by
  have hx := pd_compact 1 hcomp
  have hy := pd_compact I hcomp
  have hiy : HasCompactSupport (fun z => I * pd I f z) := by
    change HasCompactSupport ((fun _ : ℂ => I) * pd I f)
    exact hy.mul_left
  have hsub := hx.sub hiy
  have hadd := hx.add hiy
  constructor
  · change HasCompactSupport (fun z => (pd 1 f z - I * pd I f z) / 2)
    exact hsub.comp_left (g := fun z : ℂ => z / 2) (by simp)
  · change HasCompactSupport (fun z => (pd 1 f z + I * pd I f z) / 2)
    exact hadd.comp_left (g := fun z : ℂ => z / 2) (by simp)

/-- All three energy densities are genuinely Bochner integrable, already at C∞. -/
theorem plane_derivative_energies_integrable_smooth (f : ℂ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f) :
    Integrable (fun z : ℂ => ‖strongPartial f z‖ ^ 2) ∧
    Integrable (fun z : ℂ => ‖strongPartialBar f z‖ ^ 2) ∧
    Integrable (fun z : ℂ => ‖(fderiv ℝ f z) 1‖ ^ 2 +
      ‖(fderiv ℝ f z) Complex.I‖ ^ 2) := by
  have hc := partial_continuous f hf
  have hk := partial_compact f hcomp
  refine ⟨norm_sq_integrable hc.1 hk.1, norm_sq_integrable hc.2 hk.2, ?_⟩
  exact (norm_sq_integrable (pd_smooth 1 hf).continuous (pd_compact 1 hcomp)).add
    (norm_sq_integrable (pd_smooth I hf).continuous (pd_compact I hcomp))

/-- The imaginary cross density is integrable, not just formally integrable. -/
theorem plane_cross_imag_integrable_smooth (f : ℂ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f) :
    Integrable (fun z : ℂ =>
      (star ((fderiv ℝ f z) 1) * ((fderiv ℝ f z) Complex.I)).im) := by
  have hc := crossB_integrable (pd_smooth 1 hf).continuous (pd_smooth I hf).continuous
      (pd_compact 1 hcomp)
  convert hc using 1
  funext z
  simp [crossB_apply, pd, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem cross_zero (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport f) :
    (∫ z, crossB (pd 1 f z) (pd I f z)) = 0 := by
  have h1 := crossB_ibp I (pd_smooth 1 hf) hf (pd_compact 1 hcomp)
  have h2 := crossB_ibp 1 hf (pd_smooth I hf) hcomp
  have hswap : (∫ z, crossB (pd I (pd 1 f) z) (f z)) =
      -(∫ z, crossB (f z) (pd 1 (pd I f) z)) := by
    calc
      _ = ∫ z, -crossB (f z) (pd 1 (pd I f) z) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [mixed_pd f hf I 1 z, crossB_swap]
      _ = _ := integral_neg _
  rw [hswap] at h1
  linarith

/-- The mixed imaginary term vanishes by integration by parts and equality of mixed partials. -/
theorem plane_stokes_cross_imag_smooth (f : ℂ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f) :
    (∫ z : ℂ, (star ((fderiv ℝ f z) 1) * ((fderiv ℝ f z) Complex.I)).im) = 0 := by
  convert cross_zero f hf hcomp using 1
  apply integral_congr_ae
  filter_upwards with z
  simp [crossB_apply, pd, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem pointwise_energy (f : ℂ → ℂ) (z : ℂ) :
    ‖strongPartial f z‖ ^ 2 = (1 / 4 : ℝ) *
      (‖pd 1 f z‖ ^ 2 + ‖pd I f z‖ ^ 2 + 2 * crossB (pd 1 f z) (pd I f z)) ∧
    ‖strongPartialBar f z‖ ^ 2 = (1 / 4 : ℝ) *
      (‖pd 1 f z‖ ^ 2 + ‖pd I f z‖ ^ 2 - 2 * crossB (pd 1 f z) (pd I f z)) := by
  simp only [strongPartial, strongPartialBar, jetPartial, jetPartialBar, functionFlatJet,
    pd, crossB_apply, Complex.sq_norm, Complex.normSq_apply]
  norm_num
  constructor <;> ring

/-- Plane energy identity for all C∞ compactly supported complex-valued functions. -/
theorem plane_wirtinger_energy_smooth (f : ℂ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f) :
    (∫ z : ℂ, ‖strongPartial f z‖ ^ 2) =
      (1 / 4 : ℝ) * (∫ z : ℂ, ‖(fderiv ℝ f z) 1‖ ^ 2 +
        ‖(fderiv ℝ f z) I‖ ^ 2) ∧
    (∫ z : ℂ, ‖strongPartialBar f z‖ ^ 2) =
      (1 / 4 : ℝ) * (∫ z : ℂ, ‖(fderiv ℝ f z) 1‖ ^ 2 +
        ‖(fderiv ℝ f z) I‖ ^ 2) := by
  have hE := (plane_derivative_energies_integrable_smooth f hf hcomp).2.2
  change Integrable (fun z => ‖pd 1 f z‖ ^ 2 + ‖pd I f z‖ ^ 2) at hE
  have hC : Integrable (fun z => crossB (pd 1 f z) (pd I f z)) :=
    crossB_integrable (pd_smooth 1 hf).continuous (pd_smooth I hf).continuous
      (pd_compact 1 hcomp)
  have hC2 := hC.const_mul 2
  have hz := cross_zero f hf hcomp
  constructor
  · calc
      _ = ∫ z : ℂ, (1 / 4 : ℝ) *
          ((‖pd 1 f z‖ ^ 2 + ‖pd I f z‖ ^ 2) + 2 * crossB (pd 1 f z) (pd I f z)) := by
            apply integral_congr_ae
            filter_upwards with z
            exact (pointwise_energy f z).1
      _ = _ := by
        rw [integral_const_mul, integral_add hE hC2, integral_const_mul, hz]
        simp [pd]
  · calc
      _ = ∫ z : ℂ, (1 / 4 : ℝ) *
          ((‖pd 1 f z‖ ^ 2 + ‖pd I f z‖ ^ 2) - 2 * crossB (pd 1 f z) (pd I f z)) := by
            apply integral_congr_ae
            filter_upwards with z
            exact (pointwise_energy f z).2
      _ = _ := by
        rw [integral_const_mul, integral_sub hE hC2, integral_const_mul, hz]
        simp [pd]

/-- The exact preassigned version.  The preceding result is stronger: `∞`, not `⊤`. -/
theorem plane_derivative_energies_integrable (f : ℂ → ℂ)
    (hf : ContDiff ℝ ⊤ f) (hcomp : HasCompactSupport f) :
    Integrable (fun z : ℂ => ‖strongPartial f z‖ ^ 2) ∧
    Integrable (fun z : ℂ => ‖strongPartialBar f z‖ ^ 2) ∧
    Integrable (fun z : ℂ => ‖(fderiv ℝ f z) 1‖ ^ 2 +
      ‖(fderiv ℝ f z) Complex.I‖ ^ 2) :=
  plane_derivative_energies_integrable_smooth f (hf.of_le le_top) hcomp

theorem plane_stokes_cross_imag (f : ℂ → ℂ)
    (hf : ContDiff ℝ ⊤ f) (hcomp : HasCompactSupport f) :
    (∫ z : ℂ, (star ((fderiv ℝ f z) 1) * ((fderiv ℝ f z) Complex.I)).im) = 0 :=
  plane_stokes_cross_imag_smooth f (hf.of_le le_top) hcomp

theorem plane_wirtinger_energy (f : ℂ → ℂ)
    (hf : ContDiff ℝ ⊤ f) (hcomp : HasCompactSupport f) :
    (∫ z : ℂ, ‖strongPartial f z‖ ^ 2) =
      (1 / 4 : ℝ) * (∫ z : ℂ, ‖(fderiv ℝ f z) 1‖ ^ 2 +
        ‖(fderiv ℝ f z) Complex.I‖ ^ 2) ∧
    (∫ z : ℂ, ‖strongPartialBar f z‖ ^ 2) =
      (1 / 4 : ℝ) * (∫ z : ℂ, ‖(fderiv ℝ f z) 1‖ ^ 2 +
        ‖(fderiv ℝ f z) Complex.I‖ ^ 2) :=
  plane_wirtinger_energy_smooth f (hf.of_le le_top) hcomp

end Q32

#print axioms Q32.plane_derivative_energies_integrable_smooth
#print axioms Q32.plane_cross_imag_integrable_smooth
#print axioms Q32.plane_stokes_cross_imag_smooth
#print axioms Q32.plane_wirtinger_energy_smooth
#print axioms Q32.plane_derivative_energies_integrable
#print axioms Q32.plane_stokes_cross_imag
#print axioms Q32.plane_wirtinger_energy
