import Q32Mathlib

open Set MeasureTheory

namespace Q32

variable {X I : Type*} [MeasurableSpace X] [Countable I]

/-- A fixed injection into the natural numbers, also available when `I` is empty. -/
private noncomputable def glueCode (i : I) : ℕ :=
  @Encodable.encode I (Encodable.ofCountable I) i

private theorem glueCode_injective : Function.Injective (@glueCode I _) := by
  letI : Encodable I := Encodable.ofCountable I
  exact Encodable.encode_injective

/-- The chart at code `n`, empty when no chart has that code. -/
private def glueSequence (U : I → Set X) (n : ℕ) : Set X :=
  ⋃ i, ⋃ (_ : glueCode i = n), U i

private theorem glueSequence_code (U : I → Set X) (i : I) :
    glueSequence U (glueCode i) = U i := by
  ext x
  simp only [glueSequence, mem_iUnion]
  constructor
  · rintro ⟨j, hj, hx⟩
    have : j = i := glueCode_injective hj
    simpa [this] using hx
  · intro hx
    exact ⟨i, rfl, hx⟩

/-- The first chart containing a point owns that point. -/
private def gluePiece (U : I → Set X) (i : I) : Set X :=
  disjointed (glueSequence U) (glueCode i)

private theorem gluePiece_subset (U : I → Set X) (i : I) : gluePiece U i ⊆ U i := by
  simpa [gluePiece, glueSequence_code] using
    (disjointed_subset (glueSequence U) (glueCode i))

private theorem gluePiece_disjoint (U : I → Set X) :
    Pairwise (fun i j => Disjoint (gluePiece U i) (gluePiece U j)) := by
  intro i j hij
  exact disjoint_disjointed (glueSequence U) (fun h => hij (glueCode_injective h))

private theorem gluePiece_measurable (U : I → Set X) (hU : ∀ i, MeasurableSet (U i))
    (i : I) : MeasurableSet (gluePiece U i) := by
  apply MeasurableSet.disjointed
  intro n
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hU j

private theorem iUnion_gluePiece (U : I → Set X) :
    (⋃ i, gluePiece U i) = ⋃ i, U i := by
  apply Subset.antisymm
  · exact iUnion_mono (gluePiece_subset U)
  · intro x hx
    have hx' : x ∈ ⋃ n, disjointed (glueSequence U) n := by
      rw [iUnion_disjointed]
      rcases mem_iUnion.mp hx with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨glueCode i, by simpa [glueSequence_code] using hi⟩
    rcases mem_iUnion.mp hx' with ⟨n, hn⟩
    have hw := disjointed_subset (glueSequence U) n hn
    simp only [glueSequence, mem_iUnion] at hw
    rcases hw with ⟨i, hi, _⟩
    exact mem_iUnion.mpr ⟨i, by simpa [gluePiece, hi] using hn⟩

/-- Glue ambient measures by restricting each to its canonical disjoint chart piece. -/
noncomputable def countableMeasureGlue (U : I → Set X) (μ : I → Measure X) : Measure X :=
  Measure.sum (fun i => (μ i).restrict (gluePiece U i))

theorem countableMeasureGlue_restrict (U : I → Set X) (μ : I → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (i : I) : (countableMeasureGlue U μ).restrict (U i) = (μ i).restrict (U i) := by
  have hp (j : I) : MeasurableSet (gluePiece U j) := gluePiece_measurable U hU j
  have heq (j : I) : (μ j).restrict (U i ∩ gluePiece U j) =
      (μ i).restrict (U i ∩ gluePiece U j) := by
    have hsub : U i ∩ gluePiece U j ⊆ U i ∩ U j :=
      inter_subset_inter Subset.rfl (gluePiece_subset U j)
    have h := congrArg (fun m : Measure X => m.restrict (U i ∩ gluePiece U j)) (hcompat i j)
    rw [Measure.restrict_restrict_of_subset hsub, Measure.restrict_restrict_of_subset hsub] at h
    exact h.symm
  have hd : Pairwise (fun j k => Disjoint (U i ∩ gluePiece U j) (U i ∩ gluePiece U k)) := by
    intro j k hjk
    exact (gluePiece_disjoint U hjk).mono inter_subset_right inter_subset_right
  have hm (j : I) : MeasurableSet (U i ∩ gluePiece U j) := (hU i).inter (hp j)
  calc
    (countableMeasureGlue U μ).restrict (U i)
        = Measure.sum (fun j => (μ j).restrict (U i ∩ gluePiece U j)) := by
            simp only [countableMeasureGlue, Measure.restrict_sum_of_countable,
              Measure.restrict_restrict (hU i)]
    _ = Measure.sum (fun j => (μ i).restrict (U i ∩ gluePiece U j)) := by
          congr 1; funext j; exact heq j
    _ = (μ i).restrict (⋃ j, U i ∩ gluePiece U j) :=
          (Measure.restrict_iUnion hd hm).symm
    _ = (μ i).restrict (U i) := by rw [← inter_iUnion, iUnion_gluePiece, hcover, inter_univ]

theorem countableMeasureGlue_unique (U : I → Set X) (μ : I → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (ν : Measure X) (hν : ∀ i, ν.restrict (U i) = (μ i).restrict (U i)) :
    ν = countableMeasureGlue U μ := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro i
  exact (hν i).trans (countableMeasureGlue_restrict U μ hU hcover hcompat i).symm

theorem countableMeasureGlue_restrict_of_compatible
    (U : I → Set X) (μ : I → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (V : Set X) (hV : MeasurableSet V) (ν : Measure X)
    (hν : ∀ i, ν.restrict (V ∩ U i) = (μ i).restrict (V ∩ U i)) :
    (countableMeasureGlue U μ).restrict V = ν.restrict V := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro i
  calc
    ((countableMeasureGlue U μ).restrict V).restrict (U i)
        = ((countableMeasureGlue U μ).restrict (U i)).restrict V :=
          Measure.restrict_comm (hU i)
    _ = ((μ i).restrict (U i)).restrict V := by rw [countableMeasureGlue_restrict U μ hU hcover hcompat i]
    _ = (μ i).restrict (V ∩ U i) := Measure.restrict_restrict hV
    _ = ν.restrict (V ∩ U i) := (hν i).symm
    _ = (ν.restrict V).restrict (U i) := by rw [Measure.restrict_restrict (hU i), inter_comm]

theorem countableMeasureGlue_sigmaFinite (U : I → Set X) (μ : I → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (hσ : ∀ i, SigmaFinite ((μ i).restrict (U i))) :
    SigmaFinite (countableMeasureGlue U μ) := by
  letI (i : I) : SigmaFinite ((μ i).restrict (U i)) := hσ i
  let A : I × ℕ → Set X := fun p => U p.1 ∩ spanningSets ((μ p.1).restrict (U p.1)) p.2
  apply Measure.sigmaFinite_of_countable (Set.countable_range A)
  · rintro s ⟨⟨i, n⟩, rfl⟩
    change countableMeasureGlue U μ (U i ∩ spanningSets ((μ i).restrict (U i)) n) < ⊤
    calc
      countableMeasureGlue U μ (U i ∩ spanningSets ((μ i).restrict (U i)) n)
          = ((countableMeasureGlue U μ).restrict (U i))
              (spanningSets ((μ i).restrict (U i)) n) := by
                rw [Measure.restrict_apply (measurableSet_spanningSets _ n), inter_comm]
      _ = ((μ i).restrict (U i)) (spanningSets ((μ i).restrict (U i)) n) :=
            congrArg (fun m : Measure X => m (spanningSets ((μ i).restrict (U i)) n))
              (countableMeasureGlue_restrict U μ hU hcover hcompat i)
      _ < ⊤ := measure_spanningSets_lt_top ((μ i).restrict (U i)) n
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, mem_univ, iff_true]
    have hx : x ∈ ⋃ i, U i := by rw [hcover]; trivial
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    have hs : x ∈ ⋃ n, spanningSets ((μ i).restrict (U i)) n := by
      rw [iUnion_spanningSets]; trivial
    rcases mem_iUnion.mp hs with ⟨n, hn⟩
    exact ⟨A (i, n), ⟨(i, n), rfl⟩, hi, hn⟩

#print axioms countableMeasureGlue
#print axioms countableMeasureGlue_restrict
#print axioms countableMeasureGlue_unique
#print axioms countableMeasureGlue_restrict_of_compatible
#print axioms countableMeasureGlue_sigmaFinite

end Q32
