import Q32Mathlib
import AnalysisLocalPlaneConvolution

open MeasureTheory Set Filter
open scoped Convolution ENNReal ComplexConjugate

namespace Q32

/-- Convolution respects representatives, in fact at every point. -/
theorem planeSmooth_congr_ae (δ : ℝ) (f g : ℂ → ℂ)
    (hfg : f =ᵐ[(volume : Measure ℂ)] g) :
    planeSmooth δ f =ᵐ[(volume : Measure ℂ)] planeSmooth δ g := by
  have h : planeSmooth δ f = planeSmooth δ g := by
    simp only [planeSmooth_eq_planeConvolution, planeConvolution_eq_convolution]
    exact convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (Filter.EventuallyEq.rfl) hfg
  exact Filter.Eventually.of_forall (congrFun h)

private noncomputable def smoothClass (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) : Lp ℂ 2 (volume : Measure ℂ) :=
  (memLp_planeSmooth δ hδ u (Lp.memLp u)).toLp (planeSmooth δ u)

private theorem coe_smoothClass_ae (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    (smoothClass δ hδ u : ℂ → ℂ) =ᵐ[volume] planeSmooth δ u :=
  (memLp_planeSmooth δ hδ u (Lp.memLp u)).coeFn_toLp

private theorem smoothClass_add (δ : ℝ) (hδ : 0 < δ)
    (u v : Lp ℂ 2 (volume : Measure ℂ)) :
    smoothClass δ hδ (u + v) = smoothClass δ hδ u + smoothClass δ hδ v := by
  apply Lp.ext
  filter_upwards [coe_smoothClass_ae δ hδ (u + v), coe_smoothClass_ae δ hδ u,
    coe_smoothClass_ae δ hδ v, Lp.coeFn_add (smoothClass δ hδ u) (smoothClass δ hδ v),
    planeSmooth_congr_ae δ ((u + v : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ)
      (fun x => u x + v x) (Lp.coeFn_add u v)] with z hsum hu hv hadd hcongr
  have hlinear : planeSmooth δ (fun x => u x + v x) z =
      planeSmooth δ u z + planeSmooth δ v z := by
    simp only [planeSmooth, smul_add]
    exact integral_add (integrable_planeSmooth_slice δ hδ u (Lp.memLp u) z)
      (integrable_planeSmooth_slice δ hδ v (Lp.memLp v) z)
  change smoothClass δ hδ (u + v) z = (smoothClass δ hδ u + smoothClass δ hδ v) z
  simp only [hsum, hadd, Pi.add_apply, hu, hv, hcongr, hlinear]

private theorem smoothClass_smul (δ : ℝ) (hδ : 0 < δ) (c : ℂ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    smoothClass δ hδ (c • u) = c • smoothClass δ hδ u := by
  apply Lp.ext
  filter_upwards [coe_smoothClass_ae δ hδ (c • u), coe_smoothClass_ae δ hδ u,
    Lp.coeFn_smul c (smoothClass δ hδ u),
    planeSmooth_congr_ae δ ((c • u : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ)
      (fun x => c • u x) (Lp.coeFn_smul c u)] with z hcu hu hsmul hcongr
  have hlinear : planeSmooth δ (fun x => c • u x) z = c • planeSmooth δ u z := by
    simp only [planeSmooth, smul_comm (planeKernelScaled δ _) c, integral_smul]
  change smoothClass δ hδ (c • u) z = (c • smoothClass δ hδ u) z
  simpa only [hcu, hu, hsmul, Pi.smul_apply, hcongr] using hlinear

private theorem norm_smoothClass_le (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) : ‖smoothClass δ hδ u‖ ≤ ‖u‖ := by
  rw [smoothClass, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_planeSmooth_two_le δ hδ u (Lp.memLp u))

private noncomputable def smoothLinear (δ : ℝ) (hδ : 0 < δ) :
    Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun := smoothClass δ hδ
  map_add' := smoothClass_add δ hδ
  map_smul' := smoothClass_smul δ hδ

/-- Smoothing as the actual contractive complex-linear operator on planar L². -/
noncomputable def planeSmoothL2CLM (δ : ℝ) (hδ : 0 < δ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (smoothLinear δ hδ).mkContinuous 1 (fun u => by
    change ‖smoothClass δ hδ u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using norm_smoothClass_le δ hδ u)

theorem coe_planeSmoothL2CLM_ae (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    (planeSmoothL2CLM δ hδ u : ℂ → ℂ) =ᵐ[volume] planeSmooth δ u :=
  coe_smoothClass_ae δ hδ u

theorem coe_planeSmoothL2CLM_toLp_ae (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    (planeSmoothL2CLM δ hδ (hf.toLp f) : ℂ → ℂ) =ᵐ[volume] planeSmooth δ f :=
  (coe_planeSmoothL2CLM_ae δ hδ (hf.toLp f)).trans
    (planeSmooth_congr_ae δ _ f hf.coeFn_toLp)

theorem planeSmoothL2CLM_toLp (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    planeSmoothL2CLM δ hδ (hf.toLp f) =
      (memLp_planeSmooth δ hδ f hf).toLp (planeSmooth δ f) := by
  apply Lp.ext
  exact (coe_planeSmoothL2CLM_ae δ hδ (hf.toLp f)).trans
    ((planeSmooth_congr_ae δ _ f hf.coeFn_toLp).trans
      (memLp_planeSmooth δ hδ f hf).coeFn_toLp.symm)

theorem norm_planeSmoothL2CLM_le (δ : ℝ) (hδ : 0 < δ) :
    ‖planeSmoothL2CLM δ hδ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖smoothClass δ hδ u‖ ≤ 1 * ‖u‖
  simpa only [one_mul] using norm_smoothClass_le δ hδ u

/-- A.e. support is handled via an actual indicator representative. -/
theorem planeSmooth_ae_support (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ)
    (K : Set ℂ) (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ K → f x = 0) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      z ∉ {z : ℂ | ∃ x ∈ K, dist z x ≤ δ} → planeSmooth δ f z = 0 := by
  have hind : K.indicator f =ᵐ[(volume : Measure ℂ)] f := by
    filter_upwards [hsupp] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h, hx h]
  have hsupport : Function.support (K.indicator f) ⊆ K := by
    intro x hx
    by_contra h
    exact hx (Set.indicator_of_notMem h f)
  have hclosed := tsupport_planeSmooth_subset δ hδ (K.indicator f) K hK hsupport
  filter_upwards [planeSmooth_congr_ae δ (K.indicator f) f hind] with z heq hz
  have hn : z ∉ Function.support (planeSmooth δ (K.indicator f)) := by
    intro hh
    exact hz (hclosed (subset_tsupport _ hh))
  exact heq ▸ (Function.notMem_support.mp hn)

/-- The same expanded support statement for the chosen representative of the output L² class. -/
theorem planeSmoothL2CLM_ae_support (δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) (K : Set ℂ) (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ K → u x = 0) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      z ∉ {z : ℂ | ∃ x ∈ K, dist z x ≤ δ} → planeSmoothL2CLM δ hδ u z = 0 := by
  filter_upwards [planeSmooth_ae_support δ hδ u K hK hsupp,
    coe_planeSmoothL2CLM_ae δ hδ u] with z hz heq hout
  rw [heq]
  exact hz hout

/-- The probability measure whose density is the already-defined scaled kernel. -/
private noncomputable def kernelMeasure (δ : ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal (planeKernelScaled δ y))

private theorem kernel_even (δ : ℝ) (y : ℂ) :
    planeKernelScaled δ (-y) = planeKernelScaled δ y := by
  simp only [planeKernelScaled, smul_neg]
  rw [planeKernel_radial _ _ (norm_neg _)]

private theorem kernelMeasure_probability (δ : ℝ) (hδ : 0 < δ) :
    IsProbabilityMeasure (kernelMeasure δ) := by
  constructor
  change (volume : Measure ℂ).withDensity (fun y => ENNReal.ofReal (planeKernelScaled δ y)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (planeKernelScaled_integrable δ hδ)
      (Filter.Eventually.of_forall (planeKernelScaled_nonneg δ hδ)),
    planeKernelScaled_integral δ hδ]
  norm_num

private theorem integral_kernelMeasure (δ : ℝ) (hδ : 0 < δ) (H : ℂ → ℂ) :
    (∫ y, H y ∂kernelMeasure δ) = ∫ y, planeKernelScaled δ y • H y := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (planeKernelScaled_integrable δ hδ).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (planeKernelScaled_nonneg δ hδ _)]

private theorem integral_kernelMeasure_neg (δ : ℝ) (hδ : 0 < δ) (H : ℂ → ℂ) :
    (∫ y, H (-y) ∂kernelMeasure δ) = ∫ y, H y ∂kernelMeasure δ := by
  rw [integral_kernelMeasure δ hδ, integral_kernelMeasure δ hδ]
  calc
    _ = ∫ y, planeKernelScaled δ (-y) • H (-y) := by simp_rw [kernel_even]
    _ = ∫ y, planeKernelScaled δ y • H y :=
      integral_neg_eq_self (fun y => planeKernelScaled δ y • H y) volume

private theorem planeSmooth_eq_average (δ : ℝ) (hδ : 0 < δ) (f : ℂ → ℂ) (z : ℂ) :
    planeSmooth δ f z = ∫ y, f (z-y) ∂kernelMeasure δ := by
  rw [integral_kernelMeasure δ hδ]
  rfl

/-- Cauchy--Schwarz on the product measure: two L² functions have an integrable pairing. -/
private theorem integrable_inner_of_memLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F G : α → ℂ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => inner ℂ (F x) (G x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hF.toLp F) (hG.toLp G)).congr
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Both pairings in the Fubini argument are integrable on volume × the kernel probability. -/
private theorem integrable_translate_inner_prod (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (f g : ℂ → ℂ) (hf : MemLp f 2 (volume : Measure ℂ))
    (hg : MemLp g 2 (volume : Measure ℂ)) :
    Integrable (fun p : ℂ × ℂ => inner ℂ (f (p.1 - p.2)) (g p.1))
      ((volume : Measure ℂ).prod ν) ∧
    Integrable (fun p : ℂ × ℂ => inner ℂ (f p.1) (g (p.1 - p.2)))
      ((volume : Measure ℂ).prod ν) := by
  have hf' : MemLp (fun p : ℂ × ℂ => f (p.1 - p.2)) 2 ((volume : Measure ℂ).prod ν) := by
    simpa only [Function.comp_def] using (hf.comp_fst ν).comp_measurePreserving
      (measurePreserving_sub_prod (volume : Measure ℂ) ν)
  have hg' : MemLp (fun p : ℂ × ℂ => g (p.1 - p.2)) 2 ((volume : Measure ℂ).prod ν) := by
    simpa only [Function.comp_def] using (hg.comp_fst ν).comp_measurePreserving
      (measurePreserving_sub_prod (volume : Measure ℂ) ν)
  exact ⟨integrable_inner_of_memLp _ _ _ hf' (hg.comp_fst ν),
    integrable_inner_of_memLp _ _ _ (hf.comp_fst ν) hg'⟩

private theorem integral_inner_left_any (ν : Measure ℂ) (f : ℂ → ℂ) (c : ℂ) :
    (∫ y, inner ℂ (f y) c ∂ν) = inner ℂ (∫ y, f y ∂ν) c := by
  simp only [RCLike.inner_apply, integral_const_mul, integral_conj]

private theorem integral_inner_right_any (ν : Measure ℂ) (f : ℂ → ℂ) (c : ℂ) :
    (∫ y, inner ℂ c (f y) ∂ν) = inner ℂ c (∫ y, f y ∂ν) := by
  simp only [RCLike.inner_apply, ← integral_mul_const]

/-- The symmetric real radial kernel is self-adjoint on the whole complex L² space. -/
theorem planeSmoothL2CLM_selfAdjoint_pairing (δ : ℝ) (hδ : 0 < δ)
    (u v : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℂ (planeSmoothL2CLM δ hδ u) v = inner ℂ u (planeSmoothL2CLM δ hδ v) := by
  let ν := kernelMeasure δ
  letI : IsProbabilityMeasure ν := kernelMeasure_probability δ hδ
  have hint := integrable_translate_inner_prod ν u v (Lp.memLp u) (Lp.memLp v)
  calc
    inner ℂ (planeSmoothL2CLM δ hδ u) v =
        ∫ z, ∫ y, inner ℂ (u (z-y)) (v z) ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_planeSmoothL2CLM_ae δ hδ u] with z hz
      rw [hz, planeSmooth_eq_average δ hδ, ← integral_inner_left_any]
    _ = ∫ y, ∫ z, inner ℂ (u (z-y)) (v z) ∂(volume : Measure ℂ) ∂ν := by
      exact integral_integral_swap hint.1
    _ = ∫ y, ∫ z, inner ℂ (u z) (v (z+y)) ∂(volume : Measure ℂ) ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      simpa using (integral_sub_right_eq_self
        (fun z : ℂ => inner ℂ (u z) (v (z+y))) y)
    _ = ∫ y, ∫ z, inner ℂ (u z) (v (z-y)) ∂(volume : Measure ℂ) ∂ν := by
      simpa only [sub_neg_eq_add] using integral_kernelMeasure_neg δ hδ
        (fun y => ∫ z, inner ℂ (u z) (v (z-y)) ∂(volume : Measure ℂ))
    _ = ∫ z, ∫ y, inner ℂ (u z) (v (z-y)) ∂ν := by
      exact (integral_integral_swap hint.2).symm
    _ = inner ℂ u (planeSmoothL2CLM δ hδ v) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_planeSmoothL2CLM_ae δ hδ v] with z hz
      rw [hz, planeSmooth_eq_average δ hδ, ← integral_inner_right_any]

end Q32

#print axioms Q32.planeSmooth_congr_ae
#print axioms Q32.planeSmoothL2CLM
#print axioms Q32.coe_planeSmoothL2CLM_ae
#print axioms Q32.coe_planeSmoothL2CLM_toLp_ae
#print axioms Q32.planeSmoothL2CLM_toLp
#print axioms Q32.norm_planeSmoothL2CLM_le
#print axioms Q32.planeSmooth_ae_support
#print axioms Q32.planeSmoothL2CLM_ae_support
#print axioms Q32.planeSmoothL2CLM_selfAdjoint_pairing
