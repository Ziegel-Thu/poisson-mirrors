import Q32Mathlib
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Semiring

open MeasureTheory
open scoped ENNReal

namespace Q32

/-- A finite union of measure-preserving preimages, without any finiteness assumption
on the ambient measure or measurability assumption on the target set. -/
theorem analysisLimitsGrid_measure_preimage_union
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ι → α → α) (hF : ∀ i, MeasurePreserving (F i) μ μ)
    (s : Set α) (grid : Finset ι) :
    μ (⋃ i ∈ grid, (F i) ⁻¹' s) ≤ (grid.card : ℝ≥0∞) * μ s := by
  calc
    μ (⋃ i ∈ grid, (F i) ⁻¹' s) ≤ ∑ i ∈ grid, μ ((F i) ⁻¹' s) :=
      measure_biUnion_finset_le grid _
    _ ≤ ∑ _i ∈ grid, μ s := Finset.sum_le_sum fun i _ => (hF i).measure_preimage_le s
    _ = (grid.card : ℝ≥0∞) * μ s := by simp

/-- An orbit that meets the smaller neighborhood is detected at a grid time. -/
theorem analysisLimitsGrid_bad_segment_subset
    {α : Type*} (Φ : ℝ → α → α) (r : α → ℝ)
    (hLip : ∀ z, LipschitzWith 1 (fun t => r (Φ t z)))
    (T δ L : ℝ) (grid : Finset ℝ)
    (hcover : ∀ t ∈ Set.Icc 0 T, ∃ q ∈ grid, |t - q| ≤ δ) :
    {z | ∃ t ∈ Set.Icc 0 T, r (Φ t z) ≤ L * δ} ⊆
      ⋃ q ∈ grid, (Φ q) ⁻¹' {z | r z ≤ (L + 1) * δ} := by
  intro z hz
  obtain ⟨t, ht, hzt⟩ := hz
  obtain ⟨q, hq, htq⟩ := hcover t ht
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, ?_⟩⟩
  change r (Φ q z) ≤ (L + 1) * δ
  have hd : |r (Φ q z) - r (Φ t z)| ≤ |t - q| := by
    have h := (hLip z).dist_le_mul q t
    simpa [Real.dist_eq, abs_sub_comm] using h
  have := (abs_le.mp (hd.trans htq)).2
  nlinarith

/-- Finite-grid estimate. The area estimate is a separate geometric input. -/
theorem bad_segment_measure_of_grid
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (r : α → ℝ) (hr : Measurable r)
    (hLip : ∀ z, LipschitzWith 1 (fun t => r (Φ t z)))
    (T δ L C : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (hC : 0 ≤ C)
    (grid : Finset ℝ)
    (hcover : ∀ t ∈ Set.Icc 0 T, ∃ q ∈ grid, |t - q| ≤ δ)
    (hcard : (grid.card : ℝ) ≤ T / δ + 2)
    (harea : μ {z | r z ≤ (L + 1) * δ} ≤ ENNReal.ofReal (C * δ ^ 2)) :
    μ {z | ∃ t ∈ Set.Icc 0 T, r (Φ t z) ≤ L * δ} ≤
      ENNReal.ofReal (2 * C * (T * δ + δ ^ 2)) := by
  have hmul : (grid.card : ℝ) * (C * δ ^ 2) ≤
      (T / δ + 2) * (C * δ ^ 2) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have halg : (T / δ + 2) * (C * δ ^ 2) = C * (T * δ + 2 * δ ^ 2) := by
    field_simp
  have hfinal : (grid.card : ℝ) * (C * δ ^ 2) ≤ 2 * C * (T * δ + δ ^ 2) := by
    rw [halg] at hmul
    have hpos : 0 ≤ C * (T * δ) := by positivity
    nlinarith
  calc
    μ {z | ∃ t ∈ Set.Icc 0 T, r (Φ t z) ≤ L * δ} ≤
        μ (⋃ q ∈ grid, (Φ q) ⁻¹' {z | r z ≤ (L + 1) * δ}) :=
      measure_mono (analysisLimitsGrid_bad_segment_subset Φ r hLip T δ L grid hcover)
    _ ≤ (grid.card : ℝ≥0∞) * μ {z | r z ≤ (L + 1) * δ} :=
      analysisLimitsGrid_measure_preimage_union μ Φ hΦ _ grid
    _ ≤ (grid.card : ℝ≥0∞) * ENNReal.ofReal (C * δ ^ 2) := by gcongr
    _ = ENNReal.ofReal ((grid.card : ℝ) * (C * δ ^ 2)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * C * (T * δ + δ ^ 2)) :=
      ENNReal.ofReal_le_ofReal hfinal

/-- The grid consists of all natural multiples of δ up to the last one not past T. -/
noncomputable def analysisLimitsGrid_uniform (T δ : ℝ) : Finset ℝ := by
  classical
  exact (Finset.range (⌊T / δ⌋₊ + 1)).image (fun n : ℕ => (n : ℝ) * δ)

/-- Every time in the interval is within δ of the uniform grid. -/
theorem analysisLimitsGrid_uniform_cover
    (T δ : ℝ) (hδ : 0 < δ) :
    ∀ t ∈ Set.Icc 0 T, ∃ q ∈ analysisLimitsGrid_uniform T δ, |t - q| ≤ δ := by
  intro t ht
  let n := ⌊t / δ⌋₊
  refine ⟨(n : ℝ) * δ, ?_, ?_⟩
  · classical
    simp only [analysisLimitsGrid_uniform, Finset.mem_image, Finset.mem_range]
    refine ⟨n, Nat.lt_succ_of_le ?_, rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hδ.le)
  · have hlo : (n : ℝ) * δ ≤ t := by
      apply (le_div_iff₀ hδ).mp
      exact Nat.floor_le (div_nonneg ht.1 hδ.le)
    have hhi : t < ((n : ℝ) + 1) * δ := by
      apply (div_lt_iff₀ hδ).mp
      exact Nat.lt_floor_add_one (t / δ)
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    nlinarith

/-- A slightly sharper count than the T/δ+2 bound required by the interface. -/
theorem analysisLimitsGrid_uniform_card
    (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) :
    ((analysisLimitsGrid_uniform T δ).card : ℝ) ≤ T / δ + 1 := by
  classical
  have hcard : (analysisLimitsGrid_uniform T δ).card ≤ ⌊T / δ⌋₊ + 1 := by
    simpa [analysisLimitsGrid_uniform] using
      (Finset.card_image_le :
        ((Finset.range (⌊T / δ⌋₊ + 1)).image (fun n : ℕ => (n : ℝ) * δ)).card ≤
          (Finset.range (⌊T / δ⌋₊ + 1)).card)
  have hcast : ((analysisLimitsGrid_uniform T δ).card : ℝ) ≤ (⌊T / δ⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfloor := Nat.floor_le (div_nonneg hT hδ.le)
  linarith

/-- The same bad-segment estimate with the concrete uniform grid supplied internally. -/
theorem analysisLimitsGrid_bad_segment_measure
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (r : α → ℝ) (hr : Measurable r)
    (hLip : ∀ z, LipschitzWith 1 (fun t => r (Φ t z)))
    (T δ L C : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (hC : 0 ≤ C)
    (harea : μ {z | r z ≤ (L + 1) * δ} ≤ ENNReal.ofReal (C * δ ^ 2)) :
    μ {z | ∃ t ∈ Set.Icc 0 T, r (Φ t z) ≤ L * δ} ≤
      ENNReal.ofReal (2 * C * (T * δ + δ ^ 2)) := by
  apply bad_segment_measure_of_grid μ Φ hΦ r hr hLip T δ L C hT hδ hC
    (analysisLimitsGrid_uniform T δ) (analysisLimitsGrid_uniform_cover T δ hδ)
  · have hc := analysisLimitsGrid_uniform_card T δ hT hδ
    linarith
  · exact harea

#print axioms analysisLimitsGrid_measure_preimage_union
#print axioms analysisLimitsGrid_bad_segment_subset
#print axioms bad_segment_measure_of_grid
#print axioms analysisLimitsGrid_uniform
#print axioms analysisLimitsGrid_uniform_cover
#print axioms analysisLimitsGrid_uniform_card
#print axioms analysisLimitsGrid_bad_segment_measure

end Q32
