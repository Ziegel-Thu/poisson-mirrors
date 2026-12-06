import ProbabilityCountIndependence

/-!
Finite-dimensional count laws for overlapping finite-intensity regions.  We use
only nonempty membership patterns, so the exterior of the union is never assigned
a finiteness hypothesis.  The raw sample can have infinite counts; passage from
extended to natural counts is only made on a probability-one event.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Classical
open Q32.PoissonModel Q32.TotalCounts

namespace Q32.FiniteCountVectors

abbrev AtomIndex (n : ℕ) := {J : Finset (Fin n) // J.Nonempty}

def memberAtom {n : ℕ} (B : Fin n → Set (Plane × Inclination)) (J : AtomIndex n) :
    Set (Plane × Inclination) := {x | ∀ i, x ∈ B i ↔ i ∈ J.val}

def sumMap {n : ℕ} (v : AtomIndex n → ℕ) (i : Fin n) : ℕ :=
  ∑ J : AtomIndex n, if i ∈ J.val then v J else 0

/-- Membership patterns themselves are measurable, including empty regions. -/
theorem measurableSet_memberAtom {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i)) (J : AtomIndex n) : MeasurableSet (memberAtom B J) := by
  have heq : memberAtom B J = ⋂ i : Fin n, if i ∈ J.val then B i else (B i)ᶜ := by
    ext x
    simp only [memberAtom, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i
      by_cases hi : i ∈ J.val
      · simpa [hi] using (h i).mpr hi
      · have hn : x ∉ B i := fun hx => hi ((h i).mp hx)
        simpa [hi] using hn
    · intro h i
      by_cases hi : i ∈ J.val <;> simpa [hi] using h i
  rw [heq]
  exact MeasurableSet.iInter fun i => by
    split_ifs
    · exact hB i
    · exact (hB i).compl

/-- Distinct nonempty patterns have disjoint atoms. -/
theorem memberAtom_pairwiseDisjoint {n : ℕ} (B : Fin n → Set (Plane × Inclination)) :
    Pairwise (fun J K : AtomIndex n => Disjoint (memberAtom B J) (memberAtom B K)) := by
  intro J K hJK
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hJK
  apply Subtype.ext
  apply Finset.ext
  intro i
  exact (hx i).symm.trans (hy i)

/-- Every nonempty pattern is contained in each of its member sets. -/
theorem memberAtom_subset {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (J : AtomIndex n) (i : Fin n) (hi : i ∈ J.val) : memberAtom B J ⊆ B i := by
  intro x hx
  exact (hx i).mpr hi

/-- A nonempty atom has finite intensity whenever the generating sets do. -/
theorem memberAtom_intensity_ne_top {n : ℕ} (μ : Measure Inclination)
    (B : Fin n → Set (Plane × Inclination)) (hfin : ∀ i, intensity μ (B i) ≠ ⊤)
    (J : AtomIndex n) : intensity μ (memberAtom B J) ≠ ⊤ := by
  obtain ⟨i, hi⟩ := J.property
  exact ne_top_of_le_ne_top (hfin i) (measure_mono (memberAtom_subset B J i hi))

/-- Every input region is exactly the finite union of atoms whose pattern contains it. -/
theorem eq_biUnion_memberAtom {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (i : Fin n) :
    B i = ⋃ J ∈ Finset.univ.filter (fun J : AtomIndex n => i ∈ J.val), memberAtom B J := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    let S : Finset (Fin n) := Finset.univ.filter (fun j => x ∈ B j)
    have hi : i ∈ S := by simp [S, hx]
    let J : AtomIndex n := ⟨S, ⟨i, hi⟩⟩
    refine ⟨J, hi, ?_⟩
    intro j
    simp [J, S]
  · rintro ⟨J, hJ, hx⟩
    exact (hx i).mpr hJ

/-- Count decomposition is deterministic and retains infinity. -/
theorem totalCount_eq_sum_memberAtom {n : ℕ} (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i)) (ω : Raw) (i : Fin n) :
    totalCount (B i) ω = ∑ J : AtomIndex n,
      if i ∈ J.val then totalCount (memberAtom B J) ω else 0 := by
  apply ENat.toENNReal_strictMono.injective
  rw [← counting_apply ω (B i) (hB i), eq_biUnion_memberAtom B i]
  rw [measure_biUnion_finset (fun J _ K _ h => memberAtom_pairwiseDisjoint B h)
    (fun J _ => measurableSet_memberAtom B hB J)]
  simp only [Finset.sum_filter, counting_apply ω _ (measurableSet_memberAtom B hB _)]
  change _ = ENat.toENNRealRingHom _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs <;> simp

/-- There is no exterior atom even when the vector has dimension zero. -/
theorem atomIndex_zero_isEmpty : IsEmpty (AtomIndex 0) :=
  ⟨fun J => by obtain ⟨i, _⟩ := J.property; exact Fin.elim0 i⟩

/-- All the actual atom counts are simultaneously finite almost surely. -/
theorem atomCounts_ae_finite {n : ℕ} (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Fin n → Set (Plane × Inclination)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, intensity μ (B i) ≠ ⊤) :
    ∀ᵐ ω ∂rawLaw μ, ∀ J : AtomIndex n, totalCount (memberAtom B J) ω ≠ ⊤ := by
  apply ae_all_iff.mpr
  intro J
  exact (totalCount_poisson μ (memberAtom B J) (measurableSet_memberAtom B hB J)
    (memberAtom_intensity_ne_top μ B hfin J)).1

/-- Only on the event that all atom counts are finite may `toNat` commute with the sum. -/
theorem countVector_eq_sumMap_ae {n : ℕ} (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Fin n → Set (Plane × Inclination)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, intensity μ (B i) ≠ ⊤) :
    ∀ᵐ ω ∂rawLaw μ, (fun i => (totalCount (B i) ω).toNat) =
      sumMap (fun J => (totalCount (memberAtom B J) ω).toNat) := by
  filter_upwards [atomCounts_ae_finite μ B hB hfin] with ω hω
  funext i
  rw [totalCount_eq_sum_memberAtom B hB ω i]
  rw [ENat.toNat_sum (fun J _ => by split_ifs <;> simp_all)]
  unfold sumMap
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs <;> simp

/-- The finite summation map is measurable. -/
theorem measurable_sumMap {n : ℕ} : Measurable (@sumMap n) := by
  apply measurable_pi_iff.mpr
  intro i
  apply Finset.measurable_sum
  intro J hJ
  by_cases hi : i ∈ J.val
  · simpa [hi] using measurable_pi_apply J
  · simp only [hi, ↓reduceIte]
    exact measurable_const

/-- The actual atom vector has independent Poisson coordinates.  Reindex the
nonempty pattern type by a `Fin` type, apply the disjoint joint law of 010, and
transport the finite product measure back along the equivalence. -/
theorem atomCount_jointLaw {n : ℕ} (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Fin n → Set (Plane × Inclination)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, intensity μ (B i) ≠ ⊤) :
    Measure.map (fun ω => fun J : AtomIndex n => (totalCount (memberAtom B J) ω).toNat)
      (rawLaw μ) =
    Measure.pi (fun J : AtomIndex n => poissonMeasure (intensity μ (memberAtom B J)).toNNReal) := by
  let e : Fin (Fintype.card (AtomIndex n)) ≃ AtomIndex n :=
    (Fintype.equivFin (AtomIndex n)).symm
  let A : Fin (Fintype.card (AtomIndex n)) → Set (Plane × Inclination) :=
    fun k => memberAtom B (e k)
  have hm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_memberAtom B hB (e k)
  have hd : Pairwise (fun k l => Disjoint (A k) (A l)) := by
    intro k l hkl
    exact memberAtom_pairwiseDisjoint B (fun h => hkl (e.injective h))
  have hf : ∀ k, intensity μ (A k) ≠ ⊤ := fun k => memberAtom_intensity_ne_top μ B hfin (e k)
  have h010 := Q32.CountIndependence.totalCount_jointLaw μ A hm hd hf
  have hmap := congrArg (Measure.map (MeasurableEquiv.piCongrLeft (fun _ : AtomIndex n => ℕ) e)) h010
  rw [Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ : AtomIndex n => ℕ) e).measurable
    (measurable_pi_iff.mpr fun k => totalCount_toNat_measurable (A k) (hm k))] at hmap
  change _ = Measure.map _ (Measure.pi (fun k =>
    poissonMeasure (intensity μ (memberAtom B (e k))).toNNReal)) at hmap
  rw [Measure.pi_map_piCongrLeft e (β := fun _ : AtomIndex n => ℕ)
    (fun J => poissonMeasure (intensity μ (memberAtom B J)).toNNReal)] at hmap
  convert hmap using 1
  congr 1
  funext ω J
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, A]

/-- The actual count vector is the sum-map pushforward of independent atom
Poisson variables, without any disjointness assumption on the original regions. -/
theorem countVector_law {n : ℕ} (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Fin n → Set (Plane × Inclination)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, intensity μ (B i) ≠ ⊤) :
    Measure.map (fun ω => fun i => (totalCount (B i) ω).toNat) (rawLaw μ) =
    Measure.map sumMap (Measure.pi (fun J : AtomIndex n =>
      poissonMeasure (intensity μ (memberAtom B J)).toNNReal)) := by
  rw [← atomCount_jointLaw μ B hB hfin,
    Measure.map_map measurable_sumMap
      (measurable_pi_iff.mpr fun J => totalCount_toNat_measurable _ (measurableSet_memberAtom B hB J))]
  apply Measure.map_congr
  filter_upwards [countVector_eq_sumMap_ae μ B hB hfin] with ω hω
  exact hω

/-- The atom intensity vector determines the law, even for different mark laws. -/
theorem countVector_law_eq_of_atom_intensity_eq {n : ℕ}
    (μ ν : Measure Inclination) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B C : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i)) (hC : ∀ i, MeasurableSet (C i))
    (hfinB : ∀ i, intensity μ (B i) ≠ ⊤) (hfinC : ∀ i, intensity ν (C i) ≠ ⊤)
    (h : ∀ J : AtomIndex n, intensity μ (memberAtom B J) = intensity ν (memberAtom C J)) :
    Measure.map (fun ω => fun i => (totalCount (B i) ω).toNat) (rawLaw μ) =
    Measure.map (fun ω => fun i => (totalCount (C i) ω).toNat) (rawLaw ν) := by
  rw [countVector_law μ B hB hfinB, countVector_law ν C hC hfinC]
  simp_rw [h]

/-- Embed a natural count vector into the genuine ENNReal evaluation space. -/
def ennnatVector {n : ℕ} (v : Fin n → ℕ) : Fin n → ℝ≥0∞ := fun i => v i

theorem measurable_ennnatVector {n : ℕ} : Measurable (@ennnatVector n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_pi_apply i)

/-- The actual ENNReal evaluations are the natural-count vector embedded into
ENNReal, almost surely; no claim is made about arbitrary raw samples. -/
theorem countingMeasureVector_law {n : ℕ} (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Fin n → Set (Plane × Inclination)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, intensity μ (B i) ≠ ⊤) :
    Measure.map (fun ω => fun i => counting ω (B i)) (rawLaw μ) =
    Measure.map ennnatVector
      (Measure.map (fun ω => fun i => (totalCount (B i) ω).toNat) (rawLaw μ)) := by
  have hae : ∀ᵐ ω ∂rawLaw μ, ∀ i, totalCount (B i) ω ≠ ⊤ :=
    ae_all_iff.mpr fun i => (totalCount_poisson μ (B i) (hB i) (hfin i)).1
  rw [Measure.map_map measurable_ennnatVector
    (measurable_pi_iff.mpr fun i => totalCount_toNat_measurable (B i) (hB i))]
  apply Measure.map_congr
  filter_upwards [hae] with ω hω
  funext i
  rw [counting_apply ω (B i) (hB i), ← ENat.coe_toNat (hω i)]
  exact ENat.toENNReal_coe _

/-- Explicit ENNReal evaluation law as a pushforward of independent atom Poissons. -/
theorem countingMeasureVector_law_poisson {n : ℕ} (μ : Measure Inclination)
    [IsProbabilityMeasure μ] (B : Fin n → Set (Plane × Inclination))
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, intensity μ (B i) ≠ ⊤) :
    Measure.map (fun ω => fun i => counting ω (B i)) (rawLaw μ) =
    Measure.map (fun v : AtomIndex n → ℕ => ennnatVector (sumMap v))
      (Measure.pi (fun J : AtomIndex n =>
        poissonMeasure (intensity μ (memberAtom B J)).toNNReal)) := by
  rw [countingMeasureVector_law μ B hB hfin, countVector_law μ B hB hfin,
    Measure.map_map measurable_ennnatVector measurable_sumMap]
  rfl

/-- At dimension zero there is exactly one vector, with no hypotheses on the
intensity of the whole space (or on the empty family of regions). -/
theorem countVector_law_zero (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (B : Fin 0 → Set (Plane × Inclination)) :
    Measure.map (fun ω => fun i => (totalCount (B i) ω).toNat) (rawLaw μ) =
      Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  have he : (fun ω : Raw => fun i : Fin 0 => (totalCount (B i) ω).toNat) =
      (fun _ => fun i : Fin 0 => Fin.elim0 i) := by
    funext ω i
    exact Fin.elim0 i
  rw [he, Measure.map_const]
  simp

#print axioms measurableSet_memberAtom
#print axioms memberAtom_pairwiseDisjoint
#print axioms memberAtom_intensity_ne_top
#print axioms eq_biUnion_memberAtom
#print axioms totalCount_eq_sum_memberAtom
#print axioms atomIndex_zero_isEmpty
#print axioms atomCounts_ae_finite
#print axioms countVector_eq_sumMap_ae
#print axioms measurable_sumMap
#print axioms atomCount_jointLaw
#print axioms countVector_law
#print axioms countVector_law_eq_of_atom_intensity_eq
#print axioms countingMeasureVector_law
#print axioms countingMeasureVector_law_poisson
#print axioms countVector_law_zero

end Q32.FiniteCountVectors
