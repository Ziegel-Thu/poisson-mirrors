import ConfigurationEventRepresentation

/-!
# A measurable representative of the actual counting configuration

Sorted finite tuples have an injective Borel Dirac-sum map into finite
measures. Its measurable inverse is used separately on each unit cell.
Multiplicity is retained. The selector is a total Raw-valued function; only
its right-inverse identity requires actual representability.
-/
noncomputable section
open Set MeasureTheory MeasurableSpace
open scoped Classical ENNReal BigOperators

namespace Q32.ConfigurationEventSelection
open PoissonModel ConfigurationEventFiniteAtomic
open ConfigurationEventRepresentation
local notation "Config" => Measure PoissonModel.Marked
local notation "FiniteConfig" => ConfigurationEventFiniteMeasures.FiniteConfig

local instance (n : ℕ) : Nonempty (OrderedPoints n) :=
  ⟨⟨fun _ => (0, 0), monotone_const⟩⟩

theorem orderedEmbedding (n : ℕ) : MeasurableEmbedding (@orderedMeasure n) :=
  (measurable_orderedMeasure n).measurableEmbedding (orderedMeasure_injective n)

def finitePart (η : Config) : FiniteConfig :=
  if h : η univ < ⊤ then ⟨η, h⟩ else ⟨0, by simp⟩

def selectedVector (n : ℕ) (η : Config) : OrderedPoints n :=
  (orderedEmbedding n).invFun (finitePart η)

def massNat (η : Config) : ℕ := ⌊(η univ).toReal⌋₊

def candidateFromPoint (z : Grid) (p : PoissonModel.Marked) : Candidate :=
  if h : p.1 ∈ cell z then
    (⟨p.1 - gridShift z, ConfigurationRebox.sub_gridShift_mem_unitCell z _ h⟩, p.2)
  else originCandidate

def cellForSize (z : Grid) (n : ℕ) (η : Config) : CellSample :=
  (n, fun k => if hk : k < n then
    candidateFromPoint z ((selectedVector n η).val ⟨k, hk⟩) else originCandidate)

def selectedCell (z : Grid) (η : Config) : CellSample :=
  cellForSize z (massNat η) η

def selectedRaw (η : Config) : Raw := fun z =>
  selectedCell z (η.restrict (markedCell z))

theorem measurable_finitePart : Measurable finitePart := by
  have heq : (fun η : Config => (finitePart η).val) =
      (fun η : Config => if η univ < ⊤ then η else 0) := by
    funext η
    by_cases h : η univ < ⊤ <;> simp [finitePart, h]
  have hm : Measurable (fun η : Config => (finitePart η).val) := by
    rw [heq]
    exact Measurable.ite ConfigurationEventFiniteMeasures.measurableSet_finiteConfig
      measurable_id measurable_const
  exact hm.subtype_mk

theorem measurable_selectedVector (n : ℕ) : Measurable (selectedVector n) :=
  (orderedEmbedding n).measurable_invFun.comp measurable_finitePart

theorem measurable_massNat : Measurable massNat := by
  exact (ENNReal.measurable_toReal.comp (Measure.measurable_coe MeasurableSet.univ)).nat_floor

theorem measurable_candidateFromPoint (z : Grid) : Measurable (candidateFromPoint z) := by
  unfold candidateFromPoint
  simpa only [Set.mem_setOf_eq] using
    (Measurable.dite
      (f := fun p : {p : PoissonModel.Marked | p.1 ∈ cell z} =>
        ((⟨p.val.1 - gridShift z,
          ConfigurationRebox.sub_gridShift_mem_unitCell z _ p.property⟩, p.val.2) : Candidate))
      (g := fun _ => originCandidate)
      (((measurable_fst.comp measurable_subtype_coe).sub measurable_const).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtype_coe)) measurable_const
      ((cell_measurable z).preimage measurable_fst))

theorem measurable_cellForSize (z : Grid) (n : ℕ) : Measurable (cellForSize z n) := by
  apply measurable_const.prodMk
  apply measurable_pi_iff.mpr
  intro k
  by_cases hk : k < n
  · simpa only [cellForSize, dif_pos hk, Function.comp_def] using (measurable_candidateFromPoint z).comp
      ((measurable_pi_apply ⟨k, hk⟩).comp
        (measurable_subtype_coe.comp (measurable_selectedVector n)))
  · simpa only [cellForSize, dif_neg hk] using
      (measurable_const : Measurable (fun _ : Config => originCandidate))

theorem measurable_selectedCell (z : Grid) : Measurable (selectedCell z) := by
  have hm : Measurable (fun p : ℕ × Config => cellForSize z p.1 p.2) :=
    measurable_from_prod_countable_right (measurable_cellForSize z)
  exact hm.comp (measurable_massNat.prodMk measurable_id)

/-- The selection is measurable on the full ambient Giry space. -/
theorem measurable_selectedRaw : Measurable selectedRaw := by
  exact measurable_pi_iff.mpr fun z => (measurable_selectedCell z).comp
    (ConfigurationEventFiniteMeasures.measurable_restrict (markedCell z)
      (measurableSet_markedCell z))

theorem selectedVector_correct (η : Config)
    (hη : ∃ (n : ℕ) (v : Fin n → PoissonModel.Marked), η = vectorMeasure v) :
    vectorMeasure (selectedVector (massNat η) η).val = η := by
  obtain ⟨n, v, rfl⟩ := hη
  have hN : massNat (vectorMeasure v) = n := by
    simp [massNat, vectorMeasure_univ]
  rw [hN]
  obtain ⟨m, u, hu⟩ := ordered_representative v
  have hmn : m = n := by
    have hmass := congrArg (fun ξ : Config => ξ univ) hu
    simpa only [orderedMeasure, finiteVectorMeasure, vectorMeasure_univ,
      Nat.cast_inj] using hmass
  subst m
  have hfinite : finitePart (vectorMeasure v) = orderedMeasure u := by
    apply Subtype.ext
    simpa only [finitePart, vectorMeasure_univ, ENNReal.natCast_lt_top, dif_pos,
      Subtype.coe_mk] using hu.symm
  rw [selectedVector, hfinite, (orderedEmbedding n).leftInverse_invFun u]
  exact hu

/-- The selector counts exactly the supplied represented measure. -/
theorem counting_selectedRaw (η : Config) (hη : ∃ ω : Raw, counting ω = η) :
    counting (selectedRaw η) = η := by
  have hc := (representable_iff_finiteCell η).mp hη
  let N : Grid → ℕ := fun z => massNat (η.restrict (markedCell z))
  let v : ∀ z, Fin (N z) → PoissonModel.Marked :=
    fun z => (selectedVector (N z) (η.restrict (markedCell z))).val
  have hv : ∀ z, η.restrict (markedCell z) = ∑ i : Fin (N z), Measure.dirac (v z i) := by
    intro z
    exact (selectedVector_correct (η.restrict (markedCell z)) (hc z)).symm
  have hmem : ∀ z i, (v z i).1 ∈ cell z :=
    fun z i => atom_mem_cell_of_restrict_eq η z (N z) (v z) (hv z) i
  have heq : selectedRaw η = rawOfCells N v hmem := by
    funext z
    apply Prod.ext
    · rfl
    · funext k
      by_cases hk : k < N z
      · simp only [selectedRaw, selectedCell, cellForSize, rawOfCells, N,
          dif_pos hk, candidateFromPoint]
        split_ifs with hh
        · rfl
        · exact (hh (hmem z ⟨k, hk⟩)).elim
      · simp only [selectedRaw, selectedCell, cellForSize, rawOfCells, N, dif_neg hk]
  rw [heq]
  apply eq_of_restrict_cells
  intro z
  rw [restrict_counting_rawOfCells, hv z]

/-- A concrete measurable section, not an arbitrary factor field. -/
theorem exists_measurable_counting_section :
    ∃ s : Config → Raw, Measurable s ∧
      ∀ η : Config, (∃ ω : Raw, counting ω = η) → counting (s η) = η := by
  exact ⟨selectedRaw, measurable_selectedRaw, counting_selectedRaw⟩

/-- Borel descent of a representative-independent actual Raw event. -/
theorem measurableSet_descended_event {Z : Type*} [MeasurableSpace Z]
    (P : Raw → Z → Prop)
    (hP : MeasurableSet {p : Raw × Z | P p.1 p.2})
    (hinv : ∀ ω ω' : Raw, counting ω = counting ω' →
      ∀ z : Z, P ω z ↔ P ω' z) :
    MeasurableSet {p : Config × Z | ∃ ω : Raw, counting ω = p.1 ∧ P ω p.2} := by
  have heq : {p : Config × Z | ∃ ω : Raw, counting ω = p.1 ∧ P ω p.2} =
      {p : Config × Z | ∃ ω : Raw, counting ω = p.1} ∩
        {p : Config × Z | P (selectedRaw p.1) p.2} := by
    ext p
    constructor
    · rintro ⟨ω, hω, hp⟩
      have hr : ∃ ω : Raw, counting ω = p.1 := ⟨ω, hω⟩
      exact ⟨hr, (hinv ω (selectedRaw p.1)
        (hω.trans (counting_selectedRaw p.1 hr).symm) p.2).mp hp⟩
    · rintro ⟨hr, hp⟩
      exact ⟨selectedRaw p.1, counting_selectedRaw p.1 hr, hp⟩
  rw [heq]
  exact (measurableSet_representable.preimage measurable_fst).inter
    (hP.preimage ((measurable_selectedRaw.comp measurable_fst).prodMk measurable_snd))

#print axioms Q32.ConfigurationEventSelection.exists_measurable_counting_section
#print axioms Q32.ConfigurationEventSelection.measurable_selectedRaw
#print axioms Q32.ConfigurationEventSelection.counting_selectedRaw
#print axioms Q32.ConfigurationEventSelection.measurableSet_descended_event

end Q32.ConfigurationEventSelection
