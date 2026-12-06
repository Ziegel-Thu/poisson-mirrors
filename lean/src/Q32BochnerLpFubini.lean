import Q32Mathlib
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace Q32

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem l2_set_integral_norm_bound (s : Set α) (hs : MeasurableSet s)
    (hsf : μ s < ⊤) (u : Lp ℂ 2 μ) :
    (∫ x in s, ‖u x‖ ∂μ) ≤
      ‖(indicatorConstLp 2 hs hsf.ne (1 : ℝ) : Lp ℝ 2 μ)‖ * ‖u‖ := by
  let b : Lp ℝ 2 μ := indicatorConstLp 2 hs hsf.ne 1
  let a : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp (fun x => ‖u x‖)
  have ha : ‖a‖ = ‖u‖ := by
    rw [show ‖a‖ = _ from Lp.norm_toLp _ _, Lp.norm_def u, eLpNorm_norm]
  have hi : inner ℝ b a = ∫ x in s, ‖u x‖ ∂μ := by
    rw [L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hsf.ne) (c := (1 : ℝ)),
      (Lp.memLp u).norm.coeFn_toLp] with x hx hy
    change b x = _ at hx
    change a x = _ at hy
    rw [RCLike.inner_apply', hx, hy]
    by_cases h : x ∈ s <;> simp [h]
  rw [← hi, ← ha]
  exact real_inner_le_norm _ _

/-- Bochner integration in L² agrees a.e. with the pointwise integral of a
jointly measurable representative, when the L²-valued map is integrable.
Proof uses finite-set tests and Fubini, not a pointwise evaluation map on L². -/
theorem bochner_l2_ae_pointwise [SigmaFinite μ] [SigmaFinite ν]
    (F : β → Lp ℂ 2 μ) (hF : Integrable F ν) (Q : β × α → ℂ)
    (hQ : Measurable Q) (hrepr : ∀ z, (fun x => F z x) =ᵐ[μ] (fun x => Q (z,x))) :
    (fun x => (∫ z, F z ∂ν) x) =ᵐ[μ] (fun x => ∫ z, Q (z,x) ∂ν) := by
  let a := ∫ z, F z ∂ν
  have hlocal (s : Set α) (hs : MeasurableSet s) (hfin : μ s < ⊤) :
      Integrable Q (ν.prod (μ.restrict s)) := by
    have hmeas : AEStronglyMeasurable Q (ν.prod (μ.restrict s)) := hQ.aestronglyMeasurable
    letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [hs] using hfin⟩
    refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun z =>
        (((Lp.memLp (F z)).restrict s).integrable (by norm_num)).congr
          (ae_restrict_of_ae (hrepr z))
    · let C := ‖(indicatorConstLp 2 hs hfin.ne (1 : ℝ) : Lp ℝ 2 μ)‖
      apply (hF.norm.const_mul C).mono' hmeas.norm.integral_prod_right'
      apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ : α => norm_nonneg _))]
      have he : (fun x => F z x) =ᵐ[μ.restrict s] (fun x => Q (z,x)) := ae_restrict_of_ae (hrepr z)
      rw [integral_congr_ae (he.mono fun _ hx => congrArg norm hx.symm)]
      exact l2_set_integral_norm_bound s hs hfin (F z)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hfin
    letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [hs] using hfin⟩
    exact ((Lp.memLp a).restrict s).integrable (by norm_num)
  · exact fun s hs hfin => (hlocal s hs hfin).integral_prod_right
  · intro s hs hfin
    let b : Lp ℂ 2 μ := indicatorConstLp 2 hs hfin.ne 1
    have heval (u : Lp ℂ 2 μ) : innerSL ℂ b u = ∫ x in s, u x ∂μ := by
      rw [innerSL_apply_apply, L2.inner_def, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hfin.ne) (c := (1 : ℂ))]
        with x hx
      change b x = _ at hx
      rw [RCLike.inner_apply', hx]
      by_cases h : x ∈ s <;> simp [h]
    change ∫ x in s, a x ∂μ = _
    rw [← heval, show innerSL ℂ b a = ∫ z, innerSL ℂ b (F z) ∂ν from
      ((innerSL ℂ b).restrictScalars ℝ).integral_comp_comm hF |>.symm]
    simp only [heval]
    calc
      _ = ∫ z, (∫ x in s, Q (z,x) ∂μ) ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => integral_congr_ae (ae_restrict_of_ae (hrepr z))
      _ = _ := integral_integral_swap (hlocal s hs hfin)

/-- Integration in a finite-measure coordinate is L²-bounded in the
remaining coordinate. This is the fiber estimate needed for angular tests. -/
theorem memLp_two_integral_fst [IsFiniteMeasure μ] [SigmaFinite ν]
    (Q : α × β → ℂ) (hQ : MemLp Q 2 (μ.prod ν)) :
    MemLp (fun b => ∫ x, Q (x,b) ∂μ) 2 ν := by
  have hsq : Integrable (fun p => ‖Q p‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).mp hQ
  have hslice : ∀ᵐ b ∂ν, MemLp (fun x => Q (x,b)) 2 μ := by
    filter_upwards [hsq.prod_left_ae, hQ.aestronglyMeasurable.prodMk_right] with b hi hm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  let C := ‖(indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ) :
    Lp ℝ 2 μ)‖
  have hm := hQ.aestronglyMeasurable.prod_swap.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hm2 : AEStronglyMeasurable (fun b => ‖∫ x, Q (x,b) ∂μ‖ ^ 2) ν := by
    exact (continuous_norm.pow 2).comp_aestronglyMeasurable hm
  refine (hsq.integral_prod_right.const_mul (C ^ 2)).mono' hm2 ?_
  filter_upwards [hslice] with b hb
  let f (x : α) := Q (x,b)
  let u := hb.toLp f
  have hnorm : ‖u‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
    exact integral_congr_ae <| (hb.coeFn_toLp).mono (fun x hx => by
      change u x = f x at hx
      change RCLike.re (inner ℂ (u x) (u x)) = ‖f x‖ ^ 2
      rw [hx]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)
  have hbound : ‖∫ x, f x ∂μ‖ ≤ C * ‖u‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := l2_set_integral_norm_bound (μ := μ) univ MeasurableSet.univ
      (measure_lt_top μ univ) u
    have hae : (fun x => ‖u x‖) =ᵐ[μ] (fun x => ‖f x‖) :=
      hb.coeFn_toLp.mono (fun _ hx => congrArg norm hx)
    simpa only [C, Measure.restrict_univ, integral_congr_ae hae] using h
  change ‖‖∫ x, f x ∂μ‖ ^ 2‖ ≤ C ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hnorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound _

#print axioms memLp_two_integral_fst
#print axioms bochner_l2_ae_pointwise
end Q32
