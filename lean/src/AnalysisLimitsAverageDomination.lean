import AnalysisLimitsCutoff
import AnalysisLimitsAverage
import AnalysisLimitsOrbit
import Q32Mathlib

open MeasureTheory
open Filter

namespace Q32

/-- The L² functions whose pointwise norm is almost everywhere dominated by `f`. -/
noncomputable def dominatedL2Set
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    Set (Lp ℂ 2 μ) := {v | ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖f x‖}

/-- Norm limits preserve domination, by passing to an a.e. convergent subsequence. -/
theorem isClosed_dominatedL2Set
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    IsClosed (dominatedL2Set μ f) := by
  apply IsSeqClosed.isClosed
  intro u v hu huv
  change ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖f x‖
  have hu' : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ ‖f x‖ := hu
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hu', hφ] with x hx hφx
  exact le_of_tendsto (continuous_norm.tendsto (v x) |>.comp hφx)
    (Filter.Eventually.of_forall fun n => hx (φ n))

/-- Domination by a fixed function is convex over the real numbers. -/
theorem convex_dominatedL2Set
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    Convex ℝ (dominatedL2Set μ f) := by
  intro u hu v hv a b ha hb hab
  change ∀ᵐ x ∂μ, ‖(a • u + b • v) x‖ ≤ ‖f x‖
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v),
    Lp.coeFn_smul a u, Lp.coeFn_smul b v] with x hu' hv' hadd hsa hsb
  change (a • u + b • v) x = _ at hadd
  change (a • u) x = _ at hsa
  change (b • v) x = _ at hsb
  simp only [Pi.add_apply, Pi.smul_apply] at hadd hsa hsb
  rw [hadd, hsa, hsb]
  calc
    ‖a • u x + b • v x‖ ≤ ‖a • u x‖ + ‖b • v x‖ := norm_add_le _ _
    _ = a * ‖u x‖ + b * ‖v x‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ‖f x‖ + b * ‖f x‖ := add_le_add
      (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
    _ = ‖f x‖ := by rw [← add_mul, hab, one_mul]

section Domination
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) (Φ : ℝ → α → α)
variable (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
variable (hcont : ∀ b : Lp ℂ 2 μ, Continuous (fun t : ℝ =>
  Lp.compMeasurePreserving (Φ t) (hΦ t) b))
variable (G : Set α) (hG : MeasurableSet G) (f : Lp ℂ 2 μ)
variable (hf : ∀ t, Lp.compMeasurePreserving (Φ t) (hΦ t) f = f)
include μ Φ hΦ hcont G hG f hf

/-- A positive-time average of cutoff pullbacks is pointwise dominated by the invariant input. -/
theorem timeAverageL2_cutoff_norm_ae_le
    (T : ℝ) (hT : 0 < T) :
    ∀ᵐ x ∂μ, ‖(timeAverageL2 μ Φ hΦ T (cutoffL2 μ G hG f)) x‖ ≤ ‖f x‖ := by
  let a := cutoffL2 μ G hG f
  have hcut : ∀ᵐ x ∂μ, ‖a x‖ ≤ ‖f x‖ := by
    filter_upwards [cutoffL2_coeFn μ G hG f] with x hx
    change a x = _ at hx
    rw [hx]
    by_cases hxG : x ∈ G <;> simp [hxG]
  have hmem : ∀ t : ℝ, Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a ∈
      dominatedL2Set μ f := by
    intro t
    change ∀ᵐ x ∂μ,
      ‖(Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a) x‖ ≤ ‖f x‖
    have hinv := Lp.coeFn_compMeasurePreserving f (hΦ (-t))
    rw [hf (-t)] at hinv
    filter_upwards [Lp.coeFn_compMeasurePreserving a (hΦ (-t)), hinv,
      (hΦ (-t)).quasiMeasurePreserving.tendsto_ae hcut] with x ha' hf' hbound
    change ‖a (Φ (-t) x)‖ ≤ ‖f (Φ (-t) x)‖ at hbound
    simpa only [Function.comp_apply, ha', hf'] using hbound
  have h0 : volume (Set.Icc (0 : ℝ) T) ≠ 0 := by
    simp [Real.volume_Icc, hT]
  have hfin : volume (Set.Icc (0 : ℝ) T) ≠ ⊤ := by
    simp [Real.volume_Icc]
  have havg := (convex_dominatedL2Set μ f).set_average_mem
    (isClosed_dominatedL2Set μ f) h0 hfin
    (Filter.Eventually.of_forall hmem)
    (timeAverageL2_orbit_integrable μ Φ hΦ T a (hcont a))
  change timeAverageL2 μ Φ hΦ T a ∈ dominatedL2Set μ f
  convert havg using 1
  simp [setAverage_eq, timeAverageL2, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal, hT.le]

/-- Domination implies the average vanishes outside any fixed a.e. support of `f`. -/
theorem timeAverageL2_cutoff_eq_zero_off
    (T : ℝ) (hT : 0 < T) (S : Set α) (hS : MeasurableSet S)
    (hfS : ∀ᵐ x ∂μ, x ∉ S → f x = 0) :
    ∀ᵐ x ∂μ, x ∉ S → (timeAverageL2 μ Φ hΦ T (cutoffL2 μ G hG f)) x = 0 := by
  filter_upwards [timeAverageL2_cutoff_norm_ae_le μ Φ hΦ hcont G hG f hf T hT,
    hfS] with x hbound hzero hx
  have : ‖(timeAverageL2 μ Φ hΦ T (cutoffL2 μ G hG f)) x‖ ≤ 0 := by
    simpa [hzero hx] using hbound
  exact norm_le_zero_iff.mp this
end Domination
end Q32

#print axioms Q32.dominatedL2Set
#print axioms Q32.isClosed_dominatedL2Set
#print axioms Q32.convex_dominatedL2Set
#print axioms Q32.timeAverageL2_cutoff_norm_ae_le
#print axioms Q32.timeAverageL2_cutoff_eq_zero_off
