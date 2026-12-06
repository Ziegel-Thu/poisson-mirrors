import Q32Mathlib
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Q32

private theorem continuous_isometricOrbit_of_measurable_dist {E : Type*}
    [MetricSpace E] [SecondCountableTopology E] (u : ℝ → E)
    (hm : ∀ v : E, Measurable (fun t => dist (u t) v))
    (hd : ∀ t s : ℝ, dist (u t) (u s) = dist (u (t - s)) (u 0)) :
    Continuous u := by
  have hzero : ContinuousAt u 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense E
    letI : Countable D := hD.to_subtype
    let B (v : D) : Set ℝ := {t | dist (u t) v.val < ε / 2} ∩ Icc 0 1
    have hB (v : D) : MeasurableSet (B v) :=
      (measurableSet_lt (hm v.val) measurable_const).inter measurableSet_Icc
    have hcover : ⋃ v : D, B v = Icc 0 1 := by
      apply subset_antisymm
      · exact iUnion_subset fun _ => inter_subset_right
      · intro t ht
        obtain ⟨v, hv, hv'⟩ := Metric.dense_iff.mp hdense (u t) (ε / 2) (by positivity)
        exact mem_iUnion.mpr ⟨⟨v, hv'⟩, by simpa [B, Metric.mem_ball, dist_comm] using And.intro hv ht⟩
    obtain ⟨v, hv⟩ : ∃ v : D, 0 < volume (B v) := by
      by_contra! h
      have hnull := measure_iUnion_null (fun v => nonpos_iff_eq_zero.mp (h v))
      rw [hcover, Real.volume_Icc] at hnull
      norm_num at hnull
    have hfinite : volume (B v) ≠ ⊤ :=
      ne_of_lt ((measure_mono (inter_subset_right : B v ⊆ Icc 0 1)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    have hnh := Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume (B v) (hB v) hv hfinite
    obtain ⟨d, hdpos, hsub⟩ := Metric.mem_nhds_iff.mp hnh
    refine ⟨d, hdpos, fun t ht => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp (hsub (Metric.mem_ball.mpr ht))
    rw [← hd]
    have htri := dist_triangle (u a) v.val (u b)
    rw [dist_comm v.val (u b)] at htri
    have h₁ : dist (u a) v.val < ε / 2 := ha.1
    have h₂ : dist (u b) v.val < ε / 2 := hb.1
    linarith
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff] at hzero ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hzero ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [hd]
  exact h (by simpa [Real.dist_eq] using ht)

private theorem lpPullback_congr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → α} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (h : f = g) (a : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving f hf a = Lp.compMeasurePreserving g hg a := by
  subst g
  rfl

/-- Joint measurability of a measure-preserving real action on a countably
generated sigma-finite space already implies strong continuity on complex L². -/
theorem continuous_lp_pullback_real_action
    {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [SigmaFinite μ] (Φ : ℝ → α → α)
    (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hm : Measurable (Function.uncurry Φ))
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (a : Lp ℂ 2 μ) :
    Continuous (fun t : ℝ => Lp.compMeasurePreserving (Φ t) (hΦ t) a) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let U (t : ℝ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (Φ t) (hΦ t)
  have hU (t s : ℝ) (v : Lp ℂ 2 μ) : U (t+s) v = U s (U t v) := by
    have h : Φ (t+s) = Φ t ∘ Φ s := funext (hadd t s)
    change Lp.compMeasurePreserving (Φ (t+s)) (hΦ (t+s)) v =
      Lp.compMeasurePreserving (Φ s) (hΦ s) (Lp.compMeasurePreserving (Φ t) (hΦ t) v)
    rw [← Lp.compMeasurePreserving_comp_apply v (hΦ t) (hΦ s)]
    exact lpPullback_congr (hΦ _) _ h v
  have hz (v : Lp ℂ 2 μ) : U 0 v = v := by
    change Lp.compMeasurePreserving (Φ 0) (hΦ 0) v = v
    have h : Φ 0 = id := funext hzero
    exact (lpPullback_congr (hΦ 0) (MeasurePreserving.id μ) h v).trans
      (Lp.compMeasurePreserving_id_apply v)
  apply continuous_isometricOrbit_of_measurable_dist
  · intro v
    change Measurable (fun t : ℝ => dist (U t a) v)
    let g : ℝ × α → ℂ := fun p => a (Φ p.1 p.2) - v p.2
    have hg : Measurable g :=
      ((Lp.stronglyMeasurable a).measurable.comp hm).sub
        ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
    have hlin : Measurable (fun t : ℝ => ∫⁻ z, ‖g (t,z)‖ₑ ^ (2 : ℝ) ∂μ) :=
      (hg.enorm.pow_const _).lintegral_prod_right'
    have hform (t : ℝ) : dist (U t a) v =
        ((∫⁻ z, ‖g (t,z)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)).toReal := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
        (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 2
      apply lintegral_congr_ae
      filter_upwards [Lp.coeFn_sub (U t a) v, Lp.coeFn_compMeasurePreserving a (hΦ t)]
        with x hs hu
      change U t a x = _ at hu
      rw [hs, Pi.sub_apply, hu]
      rfl
    simpa only [hform] using (hlin.pow_const (1 / 2 : ℝ)).ennreal_toReal
  · intro t s
    change dist (U t a) (U s a) = dist (U (t-s) a) (U 0 a)
    rw [hz]
    calc
      dist (U t a) (U s a) = dist (U s (U (t-s) a)) (U s a) := by
        rw [← hU, sub_add_cancel]
      _ = _ := (U s).dist_map _ _

#print axioms continuous_lp_pullback_real_action
end Q32
