import ChartOrbitPointwise
import StrongCarrier
import FlatSupportMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem liftChartExpression_measurable
    (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (a : Plane × Direction → ℂ)
    (ha : Measurable a) : Measurable (liftChartExpression surface e a) := by
  classical
  letI : ProperSpace X := surface.proper
  let S := directionProj surface.regularFlat ⁻¹' e.val.source
  let g : S → ℂ := a ∘ parallelChartProductMap e ∘ directionLocalMeasurableEquiv surface.regularFlat e
  have hg : Measurable g := ha.comp ((parallelChartProductMap_measurableEmbedding e).measurable.comp
    (directionLocalMeasurableEquiv surface.regularFlat e).measurable)
  have hm : MeasurableSet S :=
    e.val.open_source.measurableSet.preimage (directionProj_measurable _)
  exact Measurable.dite (s := S) hg (g := fun _ => (0 : ℂ)) measurable_const hm

private theorem liftChartExpression_zero_off
    (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (a : Plane × Direction → ℂ)
    (C : Set Plane) (ha : ∀ w, w.1 ∉ C → a w = 0)
    (q : DirectionBundle surface.regularFlat)
    (hq : directionProj surface.regularFlat q ∉ e.val.symm '' C) :
    liftChartExpression surface e a q = 0 := by
  classical
  by_cases h : directionProj surface.regularFlat q ∈ e.val.source
  · let w := directionLocalEquiv surface.regularFlat e ⟨q, h⟩
    have hbase : (w.1 : RegularPart X sing) = directionProj surface.regularFlat q :=
      directionLocalEquiv_base surface.regularFlat e ⟨q, h⟩
    simp only [liftChartExpression, dif_pos h]
    apply ha
    intro hy
    exact hq ⟨e.val w.1, hy, (e.val.left_inv w.1.property).trans hbase⟩
  · simp [liftChartExpression, h]

private theorem chart_carrier_finite
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (e : DirectionChart (RegularPart X sing))
    (C : Set Plane) (hC : IsCompact C) (hCt : C ⊆ e.val.target) :
    μ.liouville (directionProj surface.regularFlat ⁻¹' (e.val.symm '' C)) < (⊤ : ℝ≥0∞) := by
  letI : ProperSpace X := surface.proper
  let K : Set (RegularPart X sing) := e.val.symm '' C
  have hK : MeasurableSet K :=
    (hC.image_of_continuousOn (e.val.continuousOn_symm.mono hCt)).isClosed.measurableSet
  have hKs : K ⊆ e.val.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.val.map_target (hCt hz)
  have hCK : e.val.symm ⁻¹' K ∩ e.val.target = C := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, heq⟩, hy⟩
      have he : z = y := by
        rw [← e.val.right_inv (hCt hz), heq, e.val.right_inv hy]
      rwa [← he]
    · intro hy
      exact ⟨⟨y, hy, rfl⟩, hCt hy⟩
  have hm : AEMeasurable e.val.symm ((volume : Measure Plane).restrict e.val.target) := by
    apply aemeasurable_restrict_of_measurable_subtype e.val.open_target.measurableSet
    exact e.val.continuousOn_invFun.restrict.measurable
  have hequal : μ.area K = (volume : Measure Plane) C := by
    have h := congrArg (fun m : Measure (RegularPart X sing) => m K) (μ.area_chart e)
    change (μ.area.restrict e.val.source) K =
      (Measure.map e.val.symm ((volume : Measure Plane).restrict e.val.target)) K at h
    rw [Measure.restrict_apply hK, inter_eq_left.mpr hKs,
      Measure.map_apply_of_aemeasurable hm hK] at h
    rw [Measure.restrict_apply' e.val.open_target.measurableSet, hCK] at h
    exact h
  change μ.liouville (directionProj surface.regularFlat ⁻¹' K) < _
  rw [← Measure.map_apply (directionProj_measurable _) hK,
    flatMeasures_map_directionProj, hequal]
  exact hC.measure_lt_top

private theorem lp_complex_norm_sq {A : Type*} [MeasurableSpace A]
    {ν : Measure A} (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂ν := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

/-- The complete original chart-generator statement, for the actual project
flow and the original representatives. -/
theorem flowChartTest_has_strong_derivative_verified
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.val.target)
    (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    ∃ ht : MemLp (flowChartTest surface e φ ψ) 2 μ.liouville,
    ∃ hd : MemLp (flowChartDerivative surface e φ ψ) 2 μ.liouville,
      HasDerivAt (fun t : ℝ => koopman surface μ F t
          (ht.toLp (flowChartTest surface e φ ψ)))
        (hd.toLp (flowChartDerivative surface e φ ψ)) 0 := by
  classical
  letI : ProperSpace X := surface.proper
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Direction := by
    change CompactSpace (AddCircle (2 * Real.pi))
    infer_instance
  let K := directionProj surface.regularFlat ⁻¹' (e.val.symm '' tsupport φ)
  let f := flowChartTest surface e φ ψ
  let g := flowChartDerivative surface e φ ψ
  have hK : MeasurableSet K := (directionProj_measurable _)
    ((IsCompact.image_of_continuousOn hc (e.val.continuousOn_symm.mono hs)).isClosed.measurableSet)
  have hfin : μ.liouville K < (⊤ : ℝ≥0∞) := chart_carrier_finite surface μ e _ hc hs
  have hf : Measurable f := liftChartExpression_measurable surface e _ (by
    exact ((hφ.continuous.comp continuous_fst).smul
      (hψ.comp continuous_snd)).star.measurable)
  have hv : Continuous directionVector := by
    change Continuous (fun θ : Direction => (θ.toCircle : ℂ))
    simp only [Real.Angle.coe_toCircle]
    exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)
  have hg : Measurable g := liftChartExpression_measurable surface e _ (by
    exact (((hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_fst.prodMk (hv.comp continuous_snd))).smul
      (hψ.comp continuous_snd)).star.measurable)
  have hoff (q) (hq : q ∉ K) : f q = 0 ∧ g q = 0 := by
    constructor
    · apply liftChartExpression_zero_off surface e _ (tsupport φ) _ q hq
      intro w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul, star_zero]
    · apply liftChartExpression_zero_off surface e _ (tsupport φ) _ q hq
      intro w hw
      rw [fderiv_of_notMem_tsupport ℝ hw, ContinuousLinearMap.zero_apply, zero_smul, star_zero]
  obtain ⟨M, hM, hgM⟩ := flowChartDerivative_exists_norm_bound surface e φ hφ hc ψ hψ
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hc hφ.continuous.continuousOn
  obtain ⟨D, hD⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ : IsCompact (Set.univ : Set Direction)) hψ.continuousOn
  have hfM (q) : ‖f q‖ ≤ max C 0 * max D 0 := by
    by_cases hq : directionProj surface.regularFlat q ∈ e.val.source
    · let w := directionLocalEquiv surface.regularFlat e ⟨q, hq⟩
      have hC' : ‖φ (e.val w.1)‖ ≤ max C 0 := by
        by_cases hw : e.val w.1 ∈ tsupport φ
        · exact (hC _ hw).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]
          exact le_max_right _ _
      simp only [f, flowChartTest, liftChartExpression, dif_pos hq]
      change ‖star (φ (e.val w.1) • ψ w.2)‖ ≤ _
      rw [norm_star, norm_smul]
      exact mul_le_mul hC' ((hD _ (mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · simp only [f, flowChartTest, liftChartExpression, dif_neg hq, norm_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hf2 : MemLp f 2 μ.liouville :=
    memLp_two_of_memLp_top_ae_zero_off
      (memLp_top_of_bound hf.aestronglyMeasurable _ (ae_of_all _ hfM)) hK hfin
      (ae_of_all _ fun q hq => (hoff q hq).1)
  have hg2 : MemLp g 2 μ.liouville :=
    memLp_two_of_memLp_top_ae_zero_off
      (memLp_top_of_bound hg.aestronglyMeasurable _ (ae_of_all _ hgM)) hK hfin
      (ae_of_all _ fun q hq => (hoff q hq).2)
  let T (t : ℝ) : DirectionBundle surface.regularFlat ≃ᵐ DirectionBundle surface.regularFlat :=
    { toFun := F.map t
      invFun := F.map (-t)
      left_inv := fun q => by rw [← F.add, neg_add_cancel, F.zero]
      right_inv := fun q => by rw [← F.add, add_neg_cancel, F.zero]
      measurable_toFun := (F.preserving t).measurable
      measurable_invFun := (F.preserving (-t)).measurable }
  have hgood : ∀ᵐ q ∂μ.liouville, q ∈ F.good := by
    exact ae_iff.mpr F.good_conull
  have hraw := carrier_orbit_sq_tendsto μ.liouville T F.preserving
    (fun _ => by ext q; rfl) F.zero K hK hfin f g hf hg hf2 hg2 hoff M hM
    (hgood.mono fun q hq => flowChartTest_pointwise_deriv_zero surface μ F e φ hφ hc hs ψ q hq)
    (hgood.mono fun q hq t ht =>
      flowChartTest_quotient_norm_le surface μ F e φ hφ hc hs ψ M hgM q hq t ht)
    (ae_of_all _ hgM)
  refine ⟨hf2, hg2, ?_⟩
  let u := hf2.toLp f
  let d := hg2.toLp g
  let V (t : ℝ) := koopman surface μ F t u
  have hV0 : V 0 = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u (F.preserving 0)] with x hx
    change V 0 x = u (F.map 0 x) at hx
    simpa [F.zero] using hx
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  change Tendsto (fun t => t⁻¹ • (V t - V 0)) (𝓝[≠] 0) (𝓝 d)
  rw [hV0]
  let E (t : ℝ) : PhaseL2 surface μ := t⁻¹ • (V t - u) - d
  have hE (t : ℝ) : ‖E t‖ ^ 2 = ∫ x, ‖t⁻¹ • (f (F.map t x) - f x) - g x‖^2 ∂μ.liouville := by
    rw [lp_complex_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (V t - u)) d, Lp.coeFn_smul (t⁻¹) (V t - u),
      Lp.coeFn_sub (V t) u, Lp.coeFn_compMeasurePreserving u (F.preserving t),
      (F.preserving t).quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp,
      hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
    change E t x = _ at h1
    change V t x = u (F.map t x) at h4
    change u (F.map t x) = f (F.map t x) at h5
    change u x = f x at h6
    change d x = g x at h7
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, h6, h7]
  have hsq : Tendsto (fun t => ‖E t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (fun t => ‖E t‖ ^ 2) = _ from funext hE]
    exact hraw
  have hn : Tendsto (fun t => ‖E t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsq.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

#print axioms flowChartTest_has_strong_derivative_verified
end Q32.FlatSurface.FourierParallel
