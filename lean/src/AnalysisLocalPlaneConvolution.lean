import AnalysisLocalPlaneKernel

open MeasureTheory Set Filter
open scoped Convolution ENNReal Pointwise

namespace Q32

/-- The ordinary convolution with a real kernel on the complex plane. -/
noncomputable def planeConvolution (k : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ y : ℂ, k y • f (z - y)

lemma planeConvolution_eq_convolution (k : ℂ → ℝ) (f : ℂ → ℂ) :
    planeConvolution k f = convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume := rfl

/-- A normalized nonnegative kernel contracts a uniform a.e. bound pointwise. -/
theorem planeConvolution_norm_le_of_ae (k : ℂ → ℝ) (hk : Integrable k volume)
    (hkn : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) (f : ℂ → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ᵐ x ∂(volume : Measure ℂ), ‖f x‖ ≤ H)
    (z : ℂ) : ‖planeConvolution k f z‖ ≤ H := by
  have hb : ∀ᵐ y ∂(volume : Measure ℂ), ‖f (z - y)‖ ≤ H :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae hbound
  calc
    ‖planeConvolution k f z‖ ≤ ∫ y : ℂ, k y * H := by
      apply norm_integral_le_of_norm_le (hk.mul_const H)
      filter_upwards [hb] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hkn y)]
      exact mul_le_mul_of_nonneg_left hy (hkn y)
    _ = H := by rw [integral_mul_const, hk1, one_mul]

/-- L-infinity contraction for an arbitrary nonnegative normalized integrable kernel. -/
theorem eLpNorm_planeConvolution_top_le (k : ℂ → ℝ) (hk : Integrable k volume)
    (hkn : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) (f : ℂ → ℂ)
    (hf : MemLp f ∞ (volume : Measure ℂ)) :
    eLpNorm (planeConvolution k f) ∞ volume ≤ eLpNorm f ∞ volume := by
  let H : ℝ := (eLpNorm f ∞ volume).toReal
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hbound : ∀ᵐ x ∂(volume : Measure ℂ), ‖f x‖ ≤ H := by
    have h := ae_le_eLpNormEssSup (f := f) (μ := volume)
    filter_upwards [h] with x hx
    apply (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).mp
    simpa only [← eLpNorm_exponent_top, ofReal_norm] using hx
  rw [eLpNorm_exponent_top]
  have h := eLpNormEssSup_le_of_ae_bound (f := planeConvolution k f)
    (μ := volume) (C := H) (Filter.Eventually.of_forall
      (planeConvolution_norm_le_of_ae k hk hkn hk1 f H hH hbound))
  calc
    eLpNormEssSup (planeConvolution k f) volume ≤ ENNReal.ofReal H := h
    _ = eLpNorm f ∞ volume := ENNReal.ofReal_toReal hf.eLpNorm_ne_top

/-- Compactly supported inputs have compactly supported convolutions without measurability. -/
theorem planeConvolution_hasCompactSupport (k : ℂ → ℝ) (f : ℂ → ℂ)
    (hk : HasCompactSupport k) (hf : HasCompactSupport f) :
    HasCompactSupport (planeConvolution k f) := by
  rw [planeConvolution_eq_convolution]
  exact hk.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- A closed radius bound for the kernel expands a compact support by at most that radius. -/
theorem tsupport_planeConvolution_subset (k : ℂ → ℝ) (f : ℂ → ℂ)
    (δ : ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hk : tsupport k ⊆ Metric.closedBall (0 : ℂ) δ)
    (hf : Function.support f ⊆ K) :
    tsupport (planeConvolution k f) ⊆ {z : ℂ | ∃ x ∈ K, dist z x ≤ δ} := by
  let B := Metric.closedBall (0 : ℂ) δ
  have hcompact : IsCompact (B + K) := (isCompact_closedBall (0 : ℂ) δ).add hK
  have hclosed : IsClosed (B + K) := hcompact.isClosed
  have hs : Function.support (planeConvolution k f) ⊆ B + K := by
    rw [planeConvolution_eq_convolution]
    exact (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans
      (add_subset_add (subset_trans subset_closure hk) hf)
  have ht : tsupport (planeConvolution k f) ⊆ B + K := closure_minimal hs hclosed
  intro z hz
  obtain ⟨y, hy, x, hx, rfl⟩ := ht hz
  refine ⟨x, hx, ?_⟩
  have hy' : ‖y‖ ≤ δ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
  simpa [dist_eq_norm] using hy'

/-- Averaging translates by an arbitrary probability measure is an L² contraction. -/
theorem memLp_translate_average_and_eLpNorm_le (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (f : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ)) :
    MemLp (fun z => ∫ y, f (z - y) ∂ν) 2 volume ∧
      eLpNorm (fun z => ∫ y, f (z - y) ∂ν) 2 volume ≤ eLpNorm f 2 volume := by
  let F : ℂ × ℂ → ℂ := fun p => f (p.1 - p.2)
  have hF : MemLp F 2 ((volume : Measure ℂ).prod ν) := by
    have h := (hf.comp_fst ν).comp_measurePreserving
      (measurePreserving_sub_prod (volume : Measure ℂ) ν)
    simpa only [F, Function.comp_def] using h
  have hFsq : Integrable (fun p : ℂ × ℂ => ‖F p‖ ^ 2) ((volume : Measure ℂ).prod ν) :=
    hF.integrable_norm_pow (by norm_num)
  have havmeas : AEStronglyMeasurable (fun z => ∫ y, f (z - y) ∂ν) volume := by
    simpa only [F] using hF.aestronglyMeasurable.integral_prod_right'
  have hpoint : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖∫ y, f (z - y) ∂ν‖ ^ 2 ≤ ∫ y, ‖f (z - y)‖ ^ 2 ∂ν := by
    filter_upwards [hFsq.prod_right_ae] with z hz
    have hsq : Integrable (fun y => ‖f (z - y)‖ ^ 2) ν := by simpa [F] using hz
    have hm : AEStronglyMeasurable (fun y => ‖f (z - y)‖) ν := by
      have h := Real.continuous_sqrt.comp_aestronglyMeasurable hsq.aestronglyMeasurable
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
    have hfi : Integrable (fun y => ‖f (z - y)‖) ν := by
      apply ((integrable_const (1 : ℝ)).add hsq).mono' hm
      filter_upwards with y
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (‖f (z-y)‖ - 1)]
    have hj := (convexOn_pow 2 : ConvexOn ℝ (Set.Ici 0) (fun r : ℝ => r ^ 2)).map_integral_le
      (by fun_prop) isClosed_Ici (Filter.Eventually.of_forall (fun y => norm_nonneg (f (z-y))))
      hfi (by simpa [Function.comp_def, F] using hz)
    have hn := norm_integral_le_integral_norm (μ := ν) (fun y => f (z-y))
    have hn0 : 0 ≤ ∫ y, ‖f (z-y)‖ ∂ν := integral_nonneg (fun _ => norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hj
  have hsquare : Integrable (fun z => ‖∫ y, f (z - y) ∂ν‖ ^ 2) volume := by
    apply hFsq.integral_prod_left.mono' ((continuous_pow 2).comp_aestronglyMeasurable havmeas.norm)
    filter_upwards [hpoint] with z hz
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖∫ y, f (z-y) ∂ν‖)] using hz
  have hav : MemLp (fun z => ∫ y, f (z - y) ∂ν) 2 volume :=
    (memLp_two_iff_integrable_sq_norm havmeas).2 hsquare
  refine ⟨hav, ?_⟩
  have hIntegral : (∫ z, ‖∫ y, f (z - y) ∂ν‖ ^ 2) ≤ ∫ z, ‖f z‖ ^ 2 := by
    calc
      _ ≤ ∫ z, ∫ y, ‖f (z-y)‖ ^ 2 ∂ν :=
        integral_mono_ae hsquare hFsq.integral_prod_left hpoint
      _ = ∫ y, (∫ z : ℂ, ‖f (z-y)‖ ^ 2 ∂(volume : Measure ℂ)) ∂ν := by
        apply integral_integral_swap
        convert hFsq using 1
        funext p
        rcases p with ⟨x, y⟩
        rfl
      _ = ∫ z, ‖f z‖ ^ 2 := by
        have heq : ∀ y : ℂ, (∫ z : ℂ, ‖f (z-y)‖ ^ 2 ∂(volume : Measure ℂ)) =
            ∫ z, ‖f z‖ ^ 2 := fun y => integral_sub_right_eq_self (fun z : ℂ => ‖f z‖ ^ 2) y
        simp_rw [heq]
        simp
  rw [hav.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) hIntegral (by positivity)

/-- A real nonnegative normalized integrable kernel contracts L², with no L¹ input assumption. -/
theorem memLp_planeConvolution_and_eLpNorm_le (k : ℂ → ℝ) (hk : Integrable k volume)
    (hkn : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    MemLp (planeConvolution k f) 2 volume ∧
      eLpNorm (planeConvolution k f) 2 volume ≤ eLpNorm f 2 volume := by
  let ν : Measure ℂ := (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal (k y))
  haveI : IsProbabilityMeasure ν := by
    constructor
    change (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal (k y)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk (Filter.Eventually.of_forall hkn), hk1]
    norm_num
  have heq : planeConvolution k f = fun z => ∫ y, f (z-y) ∂ν := by
    funext z
    dsimp only [planeConvolution, ν]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hk.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (hkn _)]
  rw [heq]
  exact memLp_translate_average_and_eLpNorm_le ν f hf

/-- Smoothing by the actual scaled radial plane kernel from 010. -/
noncomputable def planeSmooth (δ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ y : ℂ, (planeKernelScaled δ y) • f (z - y)

lemma planeSmooth_eq_planeConvolution (δ : ℝ) (f : ℂ → ℂ) :
    planeSmooth δ f = planeConvolution (planeKernelScaled δ) f := rfl

/-- In fact all the Bochner convolution slices are integrable for L² inputs. -/
theorem integrable_planeSmooth_slice (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) (z : ℂ) :
    Integrable (fun y => planeKernelScaled δ y • f (z-y)) volume := by
  exact (planeKernelScaled_hasCompactSupport δ hδ).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (planeKernelScaled_smooth δ hδ).continuous
    (hf.locallyIntegrable (by norm_num)) z

theorem memLp_planeSmooth (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    MemLp (planeSmooth δ f) 2 (volume : Measure ℂ) := by
  rw [planeSmooth_eq_planeConvolution]
  exact (memLp_planeConvolution_and_eLpNorm_le _ (planeKernelScaled_integrable δ hδ)
    (planeKernelScaled_nonneg δ hδ) (planeKernelScaled_integral δ hδ) f hf).1

theorem eLpNorm_planeSmooth_two_le (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    eLpNorm (planeSmooth δ f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [planeSmooth_eq_planeConvolution]
  exact (memLp_planeConvolution_and_eLpNorm_le _ (planeKernelScaled_integrable δ hδ)
    (planeKernelScaled_nonneg δ hδ) (planeKernelScaled_integral δ hδ) f hf).2

theorem eLpNorm_planeSmooth_top_le (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f ∞ (volume : Measure ℂ)) :
    eLpNorm (planeSmooth δ f) ∞ volume ≤ eLpNorm f ∞ volume := by
  rw [planeSmooth_eq_planeConvolution]
  exact eLpNorm_planeConvolution_top_le _ (planeKernelScaled_integrable δ hδ)
    (planeKernelScaled_nonneg δ hδ) (planeKernelScaled_integral δ hδ) f hf

theorem planeSmooth_norm_le (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure ℂ))
    (H : ℝ) (hH : 0 ≤ H) (hbound : ∀ x, ‖f x‖ ≤ H) (z : ℂ) :
    ‖planeSmooth δ f z‖ ≤ H := by
  exact planeConvolution_norm_le_of_ae _ (planeKernelScaled_integrable δ hδ)
    (planeKernelScaled_nonneg δ hδ) (planeKernelScaled_integral δ hδ) f H hH
    (Filter.Eventually.of_forall hbound) z

theorem tsupport_planeSmooth_subset (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hsupp : Function.support f ⊆ K) :
    tsupport (planeSmooth δ f) ⊆ {z : ℂ | ∃ x ∈ K, dist z x ≤ δ} := by
  rw [planeSmooth_eq_planeConvolution]
  exact tsupport_planeConvolution_subset _ _ δ K hK (planeKernelScaled_tsupport δ hδ) hsupp

theorem hasCompactSupport_planeSmooth (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : HasCompactSupport f) : HasCompactSupport (planeSmooth δ f) := by
  rw [planeSmooth_eq_planeConvolution]
  exact planeConvolution_hasCompactSupport _ _ (planeKernelScaled_hasCompactSupport δ hδ) hf

end Q32
