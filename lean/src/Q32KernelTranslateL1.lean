import Q32KernelTranslate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff NNReal
namespace Q32.FlatSurface.FourierParallel

def q32KernelTranslateResidual (δ t : ℝ) (z : Plane) : ℝ :=
  t⁻¹ * (planeKernel (z+(t/δ:ℝ)) - planeKernel z) -
  δ⁻¹ * positionDerivativeWeight 1 z

theorem q32_kernelTranslateResidual_integrable (δ t : ℝ) :
    Integrable (q32KernelTranslateResidual δ t) volume := by
  have hi : Integrable (fun z : Plane => planeKernel (z+(t/δ:ℝ))) volume :=
    planeKernel_integrable.comp_add_right _
  exact (((hi.sub planeKernel_integrable).const_mul t⁻¹).sub
    ((positionDerivativeWeight_integrable 1).const_mul δ⁻¹))

/-- Differentiating the translated compact smooth kernel is valid in L¹,
not just at each point. This bounds the operator-norm error for the
already proved actual translation identity. -/
theorem q32_kernelTranslateResidual_L1 (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => ∫ z : Plane, |q32KernelTranslateResidual δ t z|)
      (𝓝[≠] 0) (𝓝 0) := by
  let k := planeKernel
  obtain ⟨M,hM⟩ := planeKernel_hasCompactSupport.fderiv ℝ |>.exists_bound_of_continuous
    (planeKernel_smooth.continuous_fderiv (by simp))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let C : ℝ≥0 := ⟨M,hM₀⟩
  have hLip : LipschitzWith C k :=
    lipschitzWith_of_nnnorm_fderiv_le (planeKernel_smooth.differentiable (by simp))
      (fun z => NNReal.coe_le_coe.mp (hM z))
  let K := Metric.closedBall (0:Plane) 2
  let B := K.indicator (fun _ : Plane => 2*M/δ)
  have hb : Integrable B volume :=
    (integrableOn_const (μ := (volume : Measure Plane))
      (C := 2*M/δ) (s := K) ((isCompact_closedBall (x := (0:Plane)) (r := 2)).measure_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
  have htall : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 ∧ |t|<δ := by
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
    refine hne.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t h
    simpa [Metric.mem_ball,Real.dist_eq] using h
  have hlim (z : Plane) : Tendsto (fun t => |q32KernelTranslateResidual δ t z|) (𝓝[≠] 0) (𝓝 0) := by
    let line (t : ℝ) : Plane := z + ((t/δ : ℝ) : Plane)
    have hline : HasDerivAt line ((((δ⁻¹):ℝ):Plane)) 0 := by
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
        ((hasDerivAt_id (0:ℝ)).mul_const (δ⁻¹))).const_add z)
      change HasDerivAt (fun t : ℝ => z + ((t * δ⁻¹ : ℝ) : Plane)) (((1 * δ⁻¹ : ℝ) : Plane)) 0 at h
      simpa only [line,div_eq_mul_inv,one_mul] using h
    have hF : HasFDerivAt planeKernel (fderiv ℝ planeKernel z) (line 0) := by
      simpa [line] using (planeKernel_smooth.differentiable (by simp) z).hasFDerivAt
    have hdiff := hF.comp_hasDerivAt (0:ℝ) hline
    have hf : HasDerivAt (fun t : ℝ => k (z+(t/δ:ℝ))) (δ⁻¹ * positionDerivativeWeight 1 z) 0 := by
      change HasDerivAt (fun t : ℝ => planeKernel (z+(t/δ:ℝ))) _ _ at hdiff
      have hc : (↑(δ⁻¹) : Plane) = δ⁻¹ • (1 : Plane) := RCLike.ofReal_alg _
      have hd : (fderiv ℝ planeKernel z) (↑(δ⁻¹) : Plane) = δ⁻¹ * positionDerivativeWeight 1 z := by
        rw [hc,map_smul,smul_eq_mul,positionDerivativeWeight]
      simpa only [hd,k] using hdiff
    simpa only [q32KernelTranslateResidual,k,smul_eq_mul,zero_div,Complex.ofReal_zero,add_zero,
      Real.norm_eq_abs,sub_self,abs_zero,zero_add] using
      (hf.tendsto_slope_zero.sub (tendsto_const_nhds (x := δ⁻¹*positionDerivativeWeight 1 z))).norm
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure Plane)) (l := 𝓝[≠] (0:ℝ))
    (F := fun t z => |q32KernelTranslateResidual δ t z|) (f := fun _ => (0:ℝ)) B
    (Eventually.of_forall fun t => ((q32_kernelTranslateResidual_integrable δ t).norm.aestronglyMeasurable))
    (htall.mono (fun t ht => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_abs]
      change |q32KernelTranslateResidual δ t z| ≤ K.indicator (fun _ : Plane => 2*M/δ) z
      by_cases hK : z ∈ K
      · rw [indicator_of_mem hK]
        have hkdiff : |k (z+(t/δ:ℝ)) - k z| ≤ M * (|t|/δ) := by
          have h := hLip.dist_le_mul (z+((t/δ:ℝ):Plane)) z
          rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_left,
            Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hδ] at h
          exact h
        have hbound₁ : |t⁻¹ * (k (z+(t/δ:ℝ)) - k z)| ≤ M/δ := by
          rw [abs_mul,abs_inv]
          refine (mul_le_mul_of_nonneg_left hkdiff (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
          field_simp [abs_ne_zero.mpr ht.1] <;> ring
        have hbound₂ : |δ⁻¹ * positionDerivativeWeight 1 z| ≤ M/δ := by
          rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
          have h := ((fderiv ℝ planeKernel z).le_opNorm (1:Plane))
          rw [norm_one,mul_one] at h
          change ‖positionDerivativeWeight 1 z‖ ≤ ‖fderiv ℝ planeKernel z‖ at h
          rw [Real.norm_eq_abs] at h
          rw [div_eq_mul_inv,mul_comm M]
          exact mul_le_mul_of_nonneg_left (h.trans (hM z)) (inv_nonneg.mpr hδ.le)
        exact (abs_sub _ _).trans ((add_le_add hbound₁ hbound₂).trans_eq (by ring))
      · rw [indicator_of_notMem hK]
        have hz : 2 < ‖z‖ := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hK
        have ht' : ‖((t/δ:ℝ):Plane)‖ < 1 := by
          simpa only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hδ] using
            (div_lt_one hδ).2 ht.2
        have hz' : 1 < ‖z+(t/δ:ℝ)‖ := by
          have h := norm_sub_le (z+((t/δ:ℝ):Plane)) ((t/δ:ℝ):Plane)
          rw [add_sub_cancel_right] at h
          linarith
        rw [q32KernelTranslateResidual,planeKernel_unitSupport _ hz',
          planeKernel_unitSupport z (by linarith),positionDerivativeWeight_vanishes_outside_unit 1 z
            (by linarith)]
        simp))
    hb (Eventually.of_forall hlim)
  simpa using H

#print axioms q32_kernelTranslateResidual_L1
end Q32.FlatSurface.FourierParallel
