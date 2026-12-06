import ProbabilityCellCounts
import ProbabilityCountingMeasure
import ProbabilityPoissonSums

/-!
The actual finite-intensity marked total count. Grid cells partition the plane,
and independent actual cell counts are summed using `ProbabilityPoissonSums`.
The measure decomposition follows the elementary block-partition pattern in
Q6.1 `PathlawPopulationBlocks`; the rate summability argument follows the
finite-intensity argument in `PathlawPopulationCounts`. No SIR or enumeration
modules are imported.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open Q32.PoissonModel

namespace Q32.TotalCounts

def gridEquiv : ℕ ≃ Grid := by
  letI : Infinite Grid := Infinite.of_injective (fun z : ℤ => (z, (0 : ℤ)))
    (by intro a b h; exact congrArg Prod.fst h)
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ Grid))

theorem volume_eq_sum_cells :
    (volume : Measure Plane) = Measure.sum (fun z : Grid => volume.restrict (cell z)) := by
  rw [← Measure.restrict_iUnion cells_disjoint cell_measurable, cells_cover,
    Measure.restrict_univ]

theorem intensity_eq_sum_cells (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    intensity μ = Measure.sum (fun z : Grid => ((volume : Measure Plane).restrict (cell z)).prod μ) := by
  calc
    intensity μ = (Measure.sum (fun z : Grid => (volume : Measure Plane).restrict (cell z))).prod μ :=
      congrArg (fun ν : Measure Plane => ν.prod μ) volume_eq_sum_cells
    _ = _ := Measure.prod_sum_left _ _

theorem tsum_restrictedIntensity (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Set (Plane × Inclination)) (hB : MeasurableSet B) :
    (∑' z : Grid, (((volume : Measure Plane).restrict (cell z)).prod μ) B) = intensity μ B := by
  rw [intensity_eq_sum_cells, Measure.sum_apply _ hB]

lemma tsum_grid_reindex {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : Grid → α) :
    (∑' k : ℕ, f (gridEquiv k)) = ∑' z : Grid, f z := by
  exact gridEquiv.tsum_eq f

/-- Measurable functions of distinct cell samples remain independent. -/
theorem cell_functions_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    {E : Grid → Type*} [∀ z, MeasurableSpace (E z)] (F : ∀ z, CellSample → E z)
    (hF : ∀ z, Measurable (F z)) :
    iIndepFun (fun z ω => F z (ω z)) (rawLaw μ) := by
  exact (rawLaw_cells_independent μ).comp F hF

/-- A reindexed specialization of the existing countable Poisson-sum theorem. -/
theorem independent_poisson_grid_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Grid → Ω → ℕ) (r : Grid → ℝ≥0∞)
    (hX : ∀ z, Measurable (X z)) (hi : iIndepFun X P)
    (hlaw : ∀ z, Measure.map (X z) P = poissonMeasure (r z).toNNReal)
    (hfin : (∑' z, r z) ≠ ⊤) :
    (∀ᵐ ω ∂P, (∑' z, (X z ω : ℕ∞)) ≠ ⊤) ∧
      Measure.map (fun ω => (∑' z, (X z ω : ℕ∞)).toNat) P =
        poissonMeasure (∑' z, r z).toNNReal := by
  have hr : ∀ k, r (gridEquiv k) ≠ ⊤ := fun k =>
    ENNReal.ne_top_of_tsum_ne_top hfin (gridEquiv k)
  have hsum : (∑' k : ℕ, (r (gridEquiv k)).toNNReal) =
      (∑' z, r z).toNNReal := by
    rw [← tsum_grid_reindex r]
    exact (ENNReal.tsum_toNNReal_eq hr).symm
  have hs : Summable (fun k : ℕ => ((r (gridEquiv k)).toNNReal : ℝ)) := by
    apply NNReal.summable_coe.mpr
    apply ENNReal.tsum_coe_ne_top_iff_summable.mp
    have he : (∑' k : ℕ, ((r (gridEquiv k)).toNNReal : ℝ≥0∞)) = ∑' z, r z := by
      rw [← tsum_grid_reindex r]
      exact tsum_congr (fun k => ENNReal.coe_toNNReal (hr k))
    rwa [he]
  have hp := Q32.PoissonSums.independent_poisson_enat_sum P
    (fun k => X (gridEquiv k)) (fun k => (r (gridEquiv k)).toNNReal)
    (fun k => hX _) (hi.precomp gridEquiv.injective) (fun k => hlaw _) hs
  have hcount (ω : Ω) : (∑' k : ℕ, (X (gridEquiv k) ω : ℕ∞)) =
      ∑' z : Grid, (X z ω : ℕ∞) := tsum_grid_reindex (fun z => (X z ω : ℕ∞))
  simp_rw [hcount, hsum] at hp
  exact hp

/-- The actual cell intensities sum to the marked-plane intensity. -/
theorem tsum_cellIntensity (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Set (Plane × Inclination)) (hB : MeasurableSet B) :
    (∑' z : Grid, Q32.CellCounts.cellIntensity μ z B) = intensity μ B := by
  exact tsum_restrictedIntensity μ B hB

/-- The actual cell counts are independent across distinct grid cells. -/
theorem cellCounts_independent (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Set (Plane × Inclination)) (hB : MeasurableSet B) :
    iIndepFun (fun z => Q32.CellCounts.cellCount B z) (rawLaw μ) := by
  have h := cell_functions_independent μ
    (fun z => Q32.PoissonThinning.poissonizedCount (Q32.CellCounts.regionPreimage z B))
    (fun z => Q32.PoissonThinning.poissonizedCount_measurable _
      (Q32.CellCounts.regionPreimage_measurable z hB))
  have he : (fun z => Q32.CellCounts.cellCount B z) =
      (fun z ω => Q32.PoissonThinning.poissonizedCount
        (Q32.CellCounts.regionPreimage z B) (ω z)) := by
    funext z ω
    exact Q32.CellCounts.cellCount_eq_poissonizedCount B z ω
  rw [he]
  exact h

/-- Finite intensity gives the Poisson law for the actual sum of actual cell counts. -/
theorem cellCounts_sum_poisson (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Set (Plane × Inclination)) (hB : MeasurableSet B)
    (hfin : intensity μ B ≠ ⊤) :
    (∀ᵐ ω ∂rawLaw μ, (∑' z : Grid, (Q32.CellCounts.cellCount B z ω : ℕ∞)) ≠ ⊤) ∧
      Measure.map (fun ω => (∑' z : Grid, (Q32.CellCounts.cellCount B z ω : ℕ∞)).toNat)
        (rawLaw μ) = poissonMeasure (intensity μ B).toNNReal := by
  have hsum := independent_poisson_grid_sum (rawLaw μ) (fun z => Q32.CellCounts.cellCount B z)
    (fun z => Q32.CellCounts.cellIntensity μ z B)
    (Q32.CellCounts.cellCount_measurable B hB) (cellCounts_independent μ B hB)
    (Q32.CellCounts.cellCount_law μ B hB) (by rw [tsum_cellIntensity μ B hB]; exact hfin)
  simpa only [tsum_cellIntensity μ B hB] using hsum

/-- Every active slot belongs to exactly one cell, with multiplicity preserved. -/
theorem totalCount_eq_tsum_cellCount (B : Set (Plane × Inclination)) (ω : Raw) :
    Q32.PoissonModel.totalCount B ω =
      ∑' z : Grid, (Q32.CellCounts.cellCount B z ω : ℕ∞) := by
  rw [Q32.PoissonModel.totalCount_eq_sum_cells]
  apply tsum_congr
  intro z
  simp only [Q32.CellCounts.cellCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> rfl

/-- A finite-intensity measurable set has a finite Poisson-distributed total count. -/
theorem totalCount_poisson (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Set (Plane × Inclination)) (hB : MeasurableSet B)
    (hfin : intensity μ B ≠ ⊤) :
    (∀ᵐ ω ∂rawLaw μ, Q32.PoissonModel.totalCount B ω ≠ ⊤) ∧
      Measure.map (fun ω => (Q32.PoissonModel.totalCount B ω).toNat) (rawLaw μ) =
        poissonMeasure (intensity μ B).toNNReal := by
  simpa only [totalCount_eq_tsum_cellCount] using cellCounts_sum_poisson μ B hB hfin

#print axioms intensity
#print axioms totalCount_eq_tsum_cellCount
#print axioms totalCount_poisson
#print axioms tsum_cellIntensity
#print axioms cellCounts_independent
#print axioms cellCounts_sum_poisson
#print axioms cell_functions_independent
#print axioms independent_poisson_grid_sum
#print axioms gridEquiv
#print axioms volume_eq_sum_cells
#print axioms intensity_eq_sum_cells
#print axioms tsum_restrictedIntensity
#print axioms tsum_grid_reindex
end Q32.TotalCounts
