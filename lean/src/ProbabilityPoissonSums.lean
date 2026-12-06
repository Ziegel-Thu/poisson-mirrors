import Q32Mathlib

/-!
# Independent Poisson sums

The proofs in this module are adapted from
`Q6.1-布朗SIR/lean/src/FoundationPoissonSum.lean`.  They only use Mathlib,
and have no SIR-specific assumptions.  The finite-support lemma does not
require independence; independence is used for the distribution of the sum.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Q32.PoissonSums

lemma poissonMeasure_singleton_continuous (n : ℕ) :
    Continuous (fun r : ℝ≥0 => ProbabilityTheory.poissonMeasure r {n}) := by
  simp_rw [ProbabilityTheory.poissonMeasure_singleton]
  exact ENNReal.continuous_ofReal.comp
    (((Real.continuous_exp.comp NNReal.continuous_coe.neg).mul
      (NNReal.continuous_coe.pow n)).div_const (n.factorial : ℝ))

/-- Summable nonnegative rates yield convergence of Poisson singleton probabilities. -/
lemma poissonMeasure_partialSum_singleton_tendsto
    (r : ℕ → ℝ≥0) (hr : Summable (fun k => (r k : ℝ))) (n : ℕ) :
    Tendsto (fun N => ProbabilityTheory.poissonMeasure (∑ k ∈ Finset.range N, r k) {n})
      atTop (𝓝 (ProbabilityTheory.poissonMeasure (∑' k, r k) {n})) := by
  have hr' : Summable r := NNReal.summable_coe.mp hr
  exact (poissonMeasure_singleton_continuous n).continuousAt.tendsto.comp
    hr'.hasSum.tendsto_sum_nat

/-- The sum over any finite set of independent Poisson random variables is Poisson. -/
lemma finite_poisson_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℕ) (r : ℕ → ℝ≥0)
    (hX : ∀ k, Measurable (X k)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ k, Measure.map (X k) μ = ProbabilityTheory.poissonMeasure (r k))
    (s : Finset ℕ) :
    Measure.map (fun ω => ∑ k ∈ s, X k ω) μ =
      ProbabilityTheory.poissonMeasure (∑ k ∈ s, r k) := by
  classical
  have hzero : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
    apply Measure.ext_of_singleton
    intro n
    simp only [poissonMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton n)]
    by_cases hn : n = 0
    · subst n; simp
    · simp [hn, Ne.symm hn]
  induction s using Finset.induction_on with
  | empty => simp [hzero, Measure.map_const]
  | @insert i s hi ih =>
    have hsum : HasLaw (∑ k ∈ s, X k) (poissonMeasure (∑ k ∈ s, r k)) μ := by
      refine ⟨?_, ?_⟩
      · simpa only [Finset.sum_fn] using
          (Finset.measurable_sum s (fun k _ => hX k)).aemeasurable (μ := μ)
      · simpa only [Finset.sum_fn] using ih
    have hadd := (hind.indepFun_finsetSum_of_notMem hX hi).symm.hasLaw_add_poissonMeasure
      (show HasLaw (X i) (poissonMeasure (r i)) μ from ⟨(hX i).aemeasurable, hlaw i⟩)
      hsum
    simpa only [Finset.sum_insert hi, Finset.sum_fn, Pi.add_def] using hadd.map_eq

/-- For summable rates, only finitely many counts are nonzero almost surely. -/
lemma poisson_finite_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℕ) (r : ℕ → ℝ≥0)
    (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ k, Measure.map (X k) μ = ProbabilityTheory.poissonMeasure (r k))
    (hr : Summable (fun k => (r k : ℝ))) :
    ∀ᵐ ω ∂μ, {k | X k ω ≠ 0}.Finite := by
  have hbound (k : ℕ) : μ {ω | X k ω ≠ 0} ≤ (r k : ℝ≥0∞) := by
    have hset : X k ⁻¹' {0} = {ω | X k ω = 0} := by
      ext ω
      simp
    have hmeas : MeasurableSet {ω | X k ω = 0} :=
      hset ▸ (hX k) (measurableSet_singleton 0)
    have hzero : μ {ω | X k ω = 0} = ENNReal.ofReal (Real.exp (-(r k : ℝ))) := by
      have hm := congrArg (fun ν : Measure ℕ => ν {0}) (hlaw k)
      rw [Measure.map_apply (hX k) (measurableSet_singleton 0),
        ProbabilityTheory.poissonMeasure_singleton] at hm
      simpa [hset] using hm
    have hevent : {ω | X k ω ≠ 0} = {ω | X k ω = 0}ᶜ := rfl
    rw [hevent, measure_compl hmeas (measure_ne_top _ _),
      measure_univ, hzero, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_coe.mpr
    have he := Real.add_one_le_exp (-(r k : ℝ))
    linarith
  apply ae_finite_setOf_mem
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hr)

/-- A finitely supported natural-valued sequence has a finite ENat sum,
    and its finite partial sums eventually equal that sum's `toNat`. -/
lemma enat_sum_stabilizes (x : ℕ → ℕ) (hx : {k | x k ≠ 0}.Finite) :
    (∑' k, (x k : ℕ∞)) ≠ ⊤ ∧
      ∀ᶠ N in atTop, (∑ k ∈ Finset.range N, x k) = (∑' k, (x k : ℕ∞)).toNat := by
  classical
  obtain ⟨N, hN⟩ := hx.bddAbove
  have hs : ∀ k ∉ Finset.range (N + 1), (x k : ℕ∞) = 0 := by
    intro k hk
    have hk' : N < k := by simpa using hk
    have : x k = 0 := by
      by_contra h
      exact (not_le_of_gt hk') (hN h)
    simp [this]
  have heq : (∑' k, (x k : ℕ∞)) = ∑ k ∈ Finset.range (N + 1), (x k : ℕ∞) := tsum_eq_sum hs
  constructor
  · rw [heq]
    simp
  · filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    have hsM : ∀ k ∉ Finset.range M, (x k : ℕ∞) = 0 := by
      intro k hk
      apply hs
      simpa only [Finset.mem_range, not_lt] using le_trans hM (by simpa using hk)
    rw [tsum_eq_sum hsM, ENat.toNat_sum (by simp)]
    simp

/-- The countable ENat sum is almost surely finite, and its natural-valued
    version has the Poisson law with the sum of the rates. -/
theorem independent_poisson_enat_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (r : ℕ → ℝ≥0)
    (hX : ∀ k, Measurable (X k))
    (hind : ProbabilityTheory.iIndepFun X μ)
    (hlaw : ∀ k, Measure.map (X k) μ = ProbabilityTheory.poissonMeasure (r k))
    (hr : Summable (fun k => (r k : ℝ))) :
    (∀ᵐ ω ∂μ, (∑' k, (X k ω : ℕ∞)) ≠ ⊤) ∧
      Measure.map (fun ω => (∑' k, (X k ω : ℕ∞)).toNat) μ =
        ProbabilityTheory.poissonMeasure (∑' k, r k) := by
  classical
  let T : Ω → ℕ := fun ω => (∑' k, (X k ω : ℕ∞)).toNat
  let S : ℕ → Ω → ℕ := fun N ω => ∑ k ∈ Finset.range N, X k ω
  have hS : ∀ N, Measurable (S N) := fun N =>
    Finset.measurable_sum _ (fun k _ => hX k)
  have hfin := poisson_finite_support μ X r hX hlaw hr
  have hstab : ∀ᵐ ω ∂μ, (∑' k, (X k ω : ℕ∞)) ≠ ⊤ ∧
      ∀ᶠ N in atTop, S N ω = T ω := by
    filter_upwards [hfin] with ω hω
    exact enat_sum_stabilizes (X · ω) hω
  refine ⟨hstab.mono (fun _ h => h.1), ?_⟩
  have hT : AEMeasurable T μ := by
    apply aemeasurable_of_tendsto_metrizable_ae' (fun N => (hS N).aemeasurable)
    filter_upwards [hstab] with ω hω
    exact tendsto_nhds_of_eventually_eq hω.2
  let Y := hT.mk T
  have hY : Measurable Y := hT.measurable_mk
  have hTY : T =ᵐ[μ] Y := hT.ae_eq_mk
  calc
    Measure.map T μ = Measure.map Y μ := Measure.map_congr hTY
    _ = poissonMeasure (∑' k, r k) := by
      apply Measure.ext_of_singleton
      intro n
      rw [Measure.map_apply hY (measurableSet_singleton n)]
      have hlim : Tendsto (fun N => μ ((S N) ⁻¹' {n})) atTop
          (𝓝 (μ (Y ⁻¹' {n}))) := by
        apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
          (hY (measurableSet_singleton n)) (fun N => hS N (measurableSet_singleton n))
        filter_upwards [hstab, hTY] with ω hω heq
        filter_upwards [hω.2] with N hN
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [hN, heq]
      have hlim' := poissonMeasure_partialSum_singleton_tendsto r hr n
      have hlaws : ∀ N, μ ((S N) ⁻¹' {n}) =
          poissonMeasure (∑ k ∈ Finset.range N, r k) {n} := by
        intro N
        rw [← Measure.map_apply (hS N) (measurableSet_singleton n)]
        rw [show Measure.map (S N) μ = _ from finite_poisson_sum μ X r hX hind hlaw _]
      simp_rw [hlaws] at hlim
      exact tendsto_nhds_unique hlim hlim'

#print axioms poissonMeasure_singleton_continuous
#print axioms poissonMeasure_partialSum_singleton_tendsto
#print axioms finite_poisson_sum
#print axioms poisson_finite_support
#print axioms enat_sum_stabilizes
#print axioms independent_poisson_enat_sum

end Q32.PoissonSums
