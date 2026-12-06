import PoissonModel

/-! Extended counts use the existing PoissonModel.totalCount and counting.
These lemmas add the measurable natural observable and exact cell decomposition. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Classical
namespace Q32.PoissonModel

private lemma enat_coe_tsum_reindex {I : Type*} (f : I → ℕ∞) :
    ((∑' i, f i : ℕ∞) : ℝ≥0∞) = ∑' i, (f i : ℝ≥0∞) :=
  ENat.isClosedEmbedding_toENNReal.map_tsum f
    (g := ENat.toENNRealRingHom.toAddMonoidHom)

theorem totalCount_toNat_measurable (B : Set (Plane × Inclination))
    (hB : MeasurableSet B) : Measurable (fun ω => (totalCount B ω).toNat) :=
  (measurable_of_countable ENat.toNat).comp (totalCount_measurable B hB)

theorem totalCount_eq_sum_cells (B : Set (Plane × Inclination)) (ω : Raw) :
    totalCount B ω = ∑' z : Grid,
      ((∑ k : Fin (count ω z),
        if (point ω (z, k.val), mark ω (z, k.val)) ∈ B then (1 : ℕ) else 0) : ℕ∞) := by
  apply ENat.toENNReal_strictMono.injective
  rw [totalCount, enat_coe_tsum_reindex, enat_coe_tsum_reindex, ENNReal.tsum_prod']
  apply tsum_congr
  intro z
  rw [tsum_eq_sum (s := Finset.range (count ω z))]
  · simp only [Nat.cast_one]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      if (point ω (z, k), mark ω (z, k)) ∈ B then (1 : ℕ∞) else 0)]
    change _ = ENat.toENNRealRingHom (∑ k ∈ Finset.range (count ω z),
      if (point ω (z, k), mark ω (z, k)) ∈ B then (1 : ℕ∞) else 0)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have ha : active ω (z, k) := by simpa [active] using Finset.mem_range.mp hk
    by_cases hb : (point ω (z, k), mark ω (z, k)) ∈ B <;> simp [ha, hb]
  · intro k hk
    have ha : ¬ active ω (z, k) := by
      simpa [active, Finset.mem_range] using hk
    simp [ha]

#print axioms Q32.PoissonModel.totalCount_toNat_measurable
#print axioms Q32.PoissonModel.totalCount_eq_sum_cells
end Q32.PoissonModel
