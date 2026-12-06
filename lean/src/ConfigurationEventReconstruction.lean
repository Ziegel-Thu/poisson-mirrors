import ConfigurationRebox

/-! Cellwise finite unit-atomic measures reconstruct an actual Raw sample,
including every multiplicity. The reconstruction uses ordinary choice, with no
claim that this particular choice is measurable. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace Q32.ConfigurationEventRepresentation
open PoissonModel
abbrev Config := Measure Marked

def markedCell (z : Grid) : Set Marked := Prod.fst ⁻¹' cell z

theorem measurableSet_markedCell (z : Grid) : MeasurableSet (markedCell z) :=
  (cell_measurable z).preimage measurable_fst

theorem markedCells_disjoint : Pairwise (fun z w : Grid =>
    Disjoint (markedCell z) (markedCell w)) := by
  intro z w hzw
  exact (cells_disjoint hzw).preimage Prod.fst

theorem markedCells_cover : (⋃ z : Grid, markedCell z) = univ := by
  simp only [markedCell, ← preimage_iUnion, cells_cover, preimage_univ]

def FiniteCell (η : Config) (z : Grid) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Marked),
    η.restrict (markedCell z) = ∑ i : Fin n, Measure.dirac (v i)

theorem markedPoint_mem_cell_iff (ω : Raw) (s : Slot) (z : Grid) :
    (point ω s, mark ω s) ∈ markedCell z ↔ s.1 = z := by
  constructor
  · intro hs
    by_contra hne
    exact Set.disjoint_left.mp (cells_disjoint hne) (point_mem_cell ω s) hs
  · rintro rfl
    exact point_mem_cell ω s

theorem restrict_counting_cell (ω : Raw) (z : Grid) :
    (counting ω).restrict (markedCell z) =
      ∑ i : Fin (count ω z), Measure.dirac (point ω (z, i.val), mark ω (z, i.val)) := by
  ext B hB
  rw [Measure.restrict_apply hB, counting,
    Measure.sum_apply _ (hB.inter (measurableSet_markedCell z)), ENNReal.tsum_prod',
    Measure.finsetSum_apply]
  rw [tsum_eq_single z]
  · rw [tsum_eq_sum (s := Finset.range (count ω z))]
    · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        Measure.dirac (point ω (z, k), mark ω (z, k)) B)]
      apply Finset.sum_congr rfl
      intro k hk
      have ha : active ω (z, k) := Finset.mem_range.mp hk
      have hz : (point ω (z, k), mark ω (z, k)) ∈ markedCell z :=
        (markedPoint_mem_cell_iff ω (z, k) z).mpr rfl
      simp [ha, Measure.dirac_apply' _ hB,
        Measure.dirac_apply' _ (hB.inter (measurableSet_markedCell z)), hz,
        Set.indicator]
    · intro k hk
      have ha : ¬ active ω (z, k) := by simpa [active, Finset.mem_range] using hk
      simp [ha]
  · intro w hw
    apply ENNReal.tsum_eq_zero.mpr
    intro k
    have hz : (point ω (w, k), mark ω (w, k)) ∉ markedCell z := by
      simpa only [markedPoint_mem_cell_iff] using hw
    by_cases ha : active ω (w, k) <;>
      simp [ha, Measure.dirac_apply' _ (hB.inter (measurableSet_markedCell z)),
        hz, Set.indicator]

theorem finiteCell_counting (ω : Raw) (z : Grid) : FiniteCell (counting ω) z :=
  ⟨count ω z, (fun i => (point ω (z, i.val), mark ω (z, i.val))),
    restrict_counting_cell ω z⟩

theorem atom_mem_cell_of_restrict_eq (η : Config) (z : Grid) (n : ℕ)
    (v : Fin n → Marked)
    (h : η.restrict (markedCell z) = ∑ i : Fin n, Measure.dirac (v i))
    (i : Fin n) : (v i).1 ∈ cell z := by
  have hzero : (∑ j : Fin n, Measure.dirac (v j)) (markedCell z)ᶜ = 0 := by
    rw [← h, Measure.restrict_apply (measurableSet_markedCell z).compl]
    simp
  have hle : Measure.dirac (v i) (markedCell z)ᶜ ≤
      (∑ j : Fin n, Measure.dirac (v j)) (markedCell z)ᶜ := by
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum
      (f := fun j : Fin n => Measure.dirac (v j) (markedCell z)ᶜ)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  by_contra hi
  have hdir : Measure.dirac (v i) (markedCell z)ᶜ = 1 := by
    simp [Measure.dirac_apply' _ (measurableSet_markedCell z).compl,
      markedCell, hi, Set.indicator]
  rw [hdir, hzero] at hle
  exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hle

def originCandidate : Candidate :=
  (⟨0, by norm_num [unitCell, cell]⟩, 0)

def rawOfCells (N : Grid → ℕ) (v : ∀ z, Fin (N z) → Marked)
    (hv : ∀ z i, (v z i).1 ∈ cell z) : Raw := fun z =>
  (N z, fun n => if hn : n < N z then
    (⟨(v z ⟨n, hn⟩).1 - gridShift z,
      ConfigurationRebox.sub_gridShift_mem_unitCell z _ (hv z ⟨n, hn⟩)⟩,
      (v z ⟨n, hn⟩).2)
    else originCandidate)

theorem markedPoint_rawOfCells (N : Grid → ℕ) (v : ∀ z, Fin (N z) → Marked)
    (hv : ∀ z i, (v z i).1 ∈ cell z) (z : Grid) (i : Fin (N z)) :
    (point (rawOfCells N v hv) (z, i.val), mark (rawOfCells N v hv) (z, i.val)) =
      v z i := by
  simp only [point, mark, candidate, rawOfCells, dif_pos i.isLt]
  apply Prod.ext
  · change gridShift z + ((v z i).1 - gridShift z) = (v z i).1
    abel
  · rfl

theorem restrict_counting_rawOfCells (N : Grid → ℕ) (v : ∀ z, Fin (N z) → Marked)
    (hv : ∀ z i, (v z i).1 ∈ cell z) (z : Grid) :
    (counting (rawOfCells N v hv)).restrict (markedCell z) =
      ∑ i : Fin (N z), Measure.dirac (v z i) := by
  rw [restrict_counting_cell]
  change (∑ i : Fin (N z), Measure.dirac
    (point (rawOfCells N v hv) (z, i.val), mark (rawOfCells N v hv) (z, i.val))) = _
  simp_rw [markedPoint_rawOfCells]

theorem eq_sum_restrict_cells (η : Config) :
    η = Measure.sum (fun z : Grid => η.restrict (markedCell z)) := by
  rw [← Measure.restrict_iUnion markedCells_disjoint measurableSet_markedCell,
    markedCells_cover, Measure.restrict_univ]

theorem eq_of_restrict_cells {η ξ : Config}
    (h : ∀ z : Grid, η.restrict (markedCell z) = ξ.restrict (markedCell z)) : η = ξ := by
  rw [eq_sum_restrict_cells η, eq_sum_restrict_cells ξ]
  exact congrArg Measure.sum (funext h)

theorem exists_raw_of_finiteCell (η : Config) (h : ∀ z : Grid, FiniteCell η z) :
    ∃ ω : Raw, counting ω = η := by
  choose N v hv using h
  have hmem : ∀ z i, (v z i).1 ∈ cell z :=
    fun z i => atom_mem_cell_of_restrict_eq η z (N z) (v z) (hv z) i
  refine ⟨rawOfCells N v hmem, eq_of_restrict_cells (fun z => ?_)⟩
  rw [restrict_counting_rawOfCells, hv z]

theorem representable_iff_finiteCell (η : Config) :
    (∃ ω : Raw, counting ω = η) ↔ ∀ z : Grid, FiniteCell η z := by
  constructor
  · rintro ⟨ω, rfl⟩
    exact finiteCell_counting ω
  · exact exists_raw_of_finiteCell η

#print axioms Q32.ConfigurationEventRepresentation.restrict_counting_cell
#print axioms Q32.ConfigurationEventRepresentation.exists_raw_of_finiteCell
#print axioms Q32.ConfigurationEventRepresentation.representable_iff_finiteCell
end Q32.ConfigurationEventRepresentation
