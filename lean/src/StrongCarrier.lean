import ChartOrbitQuotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Q32.FlatSurface.FourierParallel

theorem carrier_orbit_sq_tendsto
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (T : ℝ → A ≃ᵐ A) (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hundo : ∀ t, (T (-t)) = (T t).symm)
    (hzero : ∀ x, T 0 x = x)
    (K : Set A) (hK : MeasurableSet K) (hfin : μ K < ∞)
    (f g : A → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ)
    (hfg : ∀ x ∉ K, f x = 0 ∧ g x = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hder : ∀ᵐ x ∂μ, HasDerivAt (fun t => f (T t x)) (g x) 0)
    (hqb : ∀ᵐ x ∂μ, ∀ t, t ≠ 0 → ‖t⁻¹ • (f (T t x) - f x)‖ ≤ M)
    (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) :
    Tendsto (fun t : ℝ => ∫ x, ‖t⁻¹ • (f (T t x) - f x) - g x‖^2 ∂μ)
      (𝓝[≠] 0) (𝓝 0) := by
  classical
  let q (t : ℝ) (x : A) : ℂ := t⁻¹ • (f (T t x) - f x)
  let I (t : ℝ) (x : A) : ℝ := ‖q t x - g x‖^2
  let J (t : ℝ) (x : A) : ℝ :=
    if T (-t) x ∈ K then 0 else ‖q (-t) x‖^2
  have hqm (t : ℝ) : Measurable (q t) := by
    exact ((hf.comp (T t).measurable).sub hf).const_smul (t⁻¹)
  have hIm (t : ℝ) : Measurable (I t) := ((hqm t).sub hg).norm.pow_const _
  have hJm (t : ℝ) : Measurable (J t) :=
    Measurable.piecewise ((T (-t)).measurable hK) measurable_const ((hqm (-t)).norm.pow_const _)
  have hIi (t : ℝ) : Integrable (I t) μ := by
    apply (memLp_two_iff_integrable_sq_norm ((hqm t).sub hg).aestronglyMeasurable).mp
    exact ((((hf2.comp_measurePreserving (hT t)).sub hf2).const_smul (t⁻¹)).sub hg2)
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hderK := ae_restrict_of_ae (s := K) hder
  have hqbK := ae_restrict_of_ae (s := K) hqb
  have hgbK := ae_restrict_of_ae (s := K) hgb
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hfin.ne
  have hI : Tendsto (fun t => ∫ x in K, I t x ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := I) (f := fun _ : A => (0 : ℝ)) (μ := μ.restrict K)
      (l := 𝓝[≠] (0 : ℝ)) (fun _ => (M + M)^2)
      (Eventually.of_forall fun t => (hIm t).aestronglyMeasurable)
      (hne.mono fun t ht => by
        filter_upwards [hqbK, hgbK] with x hqx hgx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb : ‖q t x - g x‖ ≤ M + M :=
          (norm_sub_le _ _).trans (add_le_add (hqx t ht) hgx)
        exact pow_le_pow_left₀ (norm_nonneg _) hb _)
      (integrable_const _) (by
        filter_upwards [hderK] with x hx
        have hlim : Tendsto (fun t => q t x) (𝓝[≠] 0) (𝓝 (g x)) := by
          simpa [q, hzero] using hx.tendsto_slope_zero
        simpa [I] using ((hlim.sub (tendsto_const_nhds (x := g x))).norm.pow 2))
    simpa using h
  have hJ : Tendsto (fun t => ∫ x in K, J t x ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := J) (f := fun _ : A => (0 : ℝ)) (μ := μ.restrict K)
      (l := 𝓝[≠] (0 : ℝ)) (fun _ => M^2)
      (Eventually.of_forall fun t => (hJm t).aestronglyMeasurable)
      (hne.mono fun t ht => by
        filter_upwards [hqbK] with x hqx
        by_cases hx : T (-t) x ∈ K
        · simp [J, hx, sq_nonneg]
        · simp only [J, if_neg hx] 
          rw [ Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hqx (-t) (neg_ne_zero.mpr ht)) _)
      (integrable_const _) (by
        filter_upwards [hderK] with x hx
        apply tendsto_const_nhds.congr'
        by_cases hfx : f x = 0
        · exact Eventually.of_forall (fun t => by
            by_cases ht : T (-t) x ∈ K
            · simp [J, ht]
            · simp [J, ht, q, hfx, (hfg _ ht).1])
        · have htc : ContinuousAt (fun t : ℝ => f (T (-t) x)) 0 := by
            have hneg : ContinuousAt (fun r : ℝ => -r) 0 := continuous_neg.continuousAt
            have hc : ContinuousAt (fun t => f (T t x)) (-(0 : ℝ)) := by
              simpa using hx.continuousAt
            exact hc.comp hneg
          have hn : ∀ᶠ t in 𝓝 (0 : ℝ), f (T (-t) x) ≠ 0 := by
            exact htc.tendsto (isOpen_ne.mem_nhds (by simpa [hzero] using hfx))
          exact (hn.filter_mono nhdsWithin_le_nhds).mono fun t ht => by
            have hm : T (-t) x ∈ K := by
              by_contra hh
              exact ht (hfg _ hh).1
            simp [J, hm])
    simpa using h
  have htrans (t : ℝ) : ∫ x in Kᶜ, I t x ∂μ = ∫ x in K, J t x ∂μ := by
    rw [← integral_indicator hK.compl, ← integral_indicator hK]
    calc
      _ = ∫ x, (Kᶜ.indicator (I t)) (T (-t) x) ∂μ := ((hT (-t)).integral_comp' _).symm
      _ = _ := by
        congr 1
        funext x
        have hu : T t (T (-t) x) = x := by rw [hundo]; exact (T t).apply_symm_apply x
        by_cases hx : x ∈ K <;> by_cases hy : T (-t) x ∈ K
        · simp [J, hx, hy]
        · simp [I, J, q, hx, hy, hu, (hfg _ hy).1, (hfg _ hy).2]
        · simp [J, hx, hy]
        · simp [I, J, q, hx, hy, hu, (hfg _ hy).1, (hfg _ hy).2, (hfg _ hx).1]
  convert hI.add hJ using 1
  · funext t
    rw [← htrans, integral_add_compl hK (hIi t)]
  · simp

#print axioms carrier_orbit_sq_tendsto
end Q32.FlatSurface.FourierParallel
