import AnalysisLimitsCutoff
import AnalysisLimitsAverage
import AnalysisLimitsOrbit
import AnalysisLimitsGoodSet
import Q32Mathlib

open MeasureTheory Filter
open scoped Topology

namespace Q32

/-- L² functions vanishing almost everywhere outside `S`. -/
noncomputable def supportedL2
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) :
    Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {v | ∀ᵐ x ∂μ, x ∉ S → v x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx _
    exact hx
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x hux hvx hsum hx
    simp only [hsum, Pi.add_apply, hux hx, hvx hx, add_zero]
  smul_mem' := by
    intro c u hu
    filter_upwards [hu, Lp.coeFn_smul c u] with x hux hsmul hx
    simp only [hsmul, Pi.smul_apply, hux hx, smul_zero]

/-- The support constraint is closed for the L² norm, even for infinite measures. -/
theorem isClosed_supportedL2
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (hS : MeasurableSet S) : IsClosed (supportedL2 μ S : Set (Lp ℂ 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  have hf' : ∀ n, ∀ᵐ x ∂μ, x ∉ S → f n x = 0 := hf
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  change ∀ᵐ x ∂μ, x ∉ S → g x = 0
  filter_upwards [countable_iInter_mem.mpr hf', hφ] with x hx hlim hxS
  have hzero : ∀ n, f (φ n) x = 0 := fun n => (Set.mem_iInter.mp hx (φ n)) hxS
  have hlim' : Tendsto (fun n => f (φ n) x) atTop (𝓝 (0 : ℂ)) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hlim hlim'

/-- Bochner integration preserves this closed support subspace. -/
theorem integral_mem_supportedL2
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S) (ν : Measure β)
    (F : β → Lp ℂ 2 μ) (hF : Integrable F ν)
    (hmem : ∀ᵐ t ∂ν, F t ∈ supportedL2 μ S) :
    (∫ t, F t ∂ν) ∈ supportedL2 μ S := by
  let V := supportedL2 μ S
  letI : IsClosed (V : Set (Lp ℂ 2 μ)) := isClosed_supportedL2 μ S hS
  have hquot : (V.mkQL (∫ t, F t ∂ν)) = 0 := by
    rw [← V.mkQL.integral_comp_comm hF]
    apply integral_eq_zero_of_ae
    filter_upwards [hmem] with t ht
    exact (Submodule.Quotient.mk_eq_zero V).2 ht
  exact (Submodule.Quotient.mk_eq_zero V).1 hquot

section SafeSupport
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) (Φ : ℝ → α → α)
variable (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
variable (hzero : ∀ z, Φ 0 z = z)
variable (hadd : ∀ s t : ℝ, ∀ z, Φ (s + t) z = Φ s (Φ t z))
variable (hcont : ∀ b : Lp ℂ 2 μ, Continuous (fun t : ℝ =>
  Lp.compMeasurePreserving (Φ t) (hΦ t) b))
include μ Φ hΦ hzero hadd hcont

/-- Forward transport of `G` into `S` gives support of the averaged negative pullbacks. -/
theorem timeAverageL2_cutoff_supported
    (G S : Set α) (hG : MeasurableSet G) (hS : MeasurableSet S)
    (T : ℝ) (htransfer : ∀ t ∈ Set.Icc (0 : ℝ) T, Φ t '' G ⊆ S)
    (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, x ∉ S → (timeAverageL2 μ Φ hΦ T (cutoffL2 μ G hG f)) x = 0 := by
  have htime : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) (cutoffL2 μ G hG f) ∈
        supportedL2 μ S := by
    intro t ht
    change ∀ᵐ x ∂μ, x ∉ S →
      (Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) (cutoffL2 μ G hG f)) x = 0
    have hcut := (hΦ (-t)).quasiMeasurePreserving.tendsto_ae.eventually
      (cutoffL2_coeFn μ G hG f)
    filter_upwards [Lp.coeFn_compMeasurePreserving (cutoffL2 μ G hG f) (hΦ (-t)), hcut]
      with x hcomp hcutx hxS
    have hnot : Φ (-t) x ∉ G := by
      intro hxG
      apply hxS
      apply htransfer t ht
      refine ⟨Φ (-t) x, hxG, ?_⟩
      rw [← hadd t (-t) x, add_neg_cancel, hzero]
    change (cutoffL2 μ G hG f) (Φ (-t) x) = _ at hcutx
    change (Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) (cutoffL2 μ G hG f)) x = _ at hcomp
    simp only [Function.comp_apply] at hcomp
    rw [hcomp, hcutx]
    exact Set.indicator_of_notMem hnot _
  have hmem : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) (cutoffL2 μ G hG f) ∈
        supportedL2 μ S := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact htime t ht
  have hint := integral_mem_supportedL2 μ S hS _ _
    (timeAverageL2_orbit_integrable μ Φ hΦ T (cutoffL2 μ G hG f) (hcont _)) hmem
  have hscaled := ((supportedL2 μ S).restrictScalars ℝ).smul_mem T⁻¹ hint
  exact hscaled

/-- The average of a cutoff to the genuine good-orbit set vanishes on the unsafe region. -/
theorem timeAverageL2_goodOrbitSet_supported
    (r : α → ℝ) (hr : Measurable r)
    (horbit : ∀ z, Continuous (fun t : ℝ => r (Φ t z)))
    (T c : ℝ) (f : Lp ℂ 2 μ) :
    let G := goodOrbitSet Φ r T c
    let hG : MeasurableSet G := measurableSet_goodOrbitSet Φ r T c
      (fun t => hr.comp (hΦ t).measurable) horbit
    ∀ᵐ x ∂μ, r x ≤ c → (timeAverageL2 μ Φ hΦ T (cutoffL2 μ G hG f)) x = 0 := by
  dsimp only
  have hsafe := timeAverageL2_cutoff_supported μ Φ hΦ hzero hadd hcont
    (goodOrbitSet Φ r T c) {z | c < r z}
    (measurableSet_goodOrbitSet Φ r T c (fun t => hr.comp (hΦ t).measurable) horbit)
    (measurableSet_lt measurable_const hr) T
    (fun t ht => goodOrbitSet_image_subset Φ r T c t ht) f
  filter_upwards [hsafe] with x hx hxc
  exact hx (not_lt.mpr hxc)

end SafeSupport
end Q32

#print axioms Q32.supportedL2
#print axioms Q32.isClosed_supportedL2
#print axioms Q32.integral_mem_supportedL2
#print axioms Q32.timeAverageL2_cutoff_supported
#print axioms Q32.timeAverageL2_goodOrbitSet_supported

#check @Q32.supportedL2
#check @Q32.isClosed_supportedL2
#check @Q32.integral_mem_supportedL2
#check @Q32.timeAverageL2_cutoff_supported
#check @Q32.timeAverageL2_goodOrbitSet_supported
