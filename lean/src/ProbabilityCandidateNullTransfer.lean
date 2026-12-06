import PoissonCandidateLaws
import ProbabilityTripleDegeneracy

/-! Transfer fixed-angle geometric null events to the genuine independent candidate slots. -/
noncomputable section

open Set MeasureTheory ProbabilityTheory
open Q32.PoissonModel Q32.SegmentIncidence

namespace Q32.CandidateNullTransfer

abbrev Marked := PoissonModel.Marked

def markedPoint (ω : Raw) (s : Slot) : Marked := (point ω s, mark ω s)

def slotLaw (μ : Measure Inclination) (s : Slot) : Measure Marked :=
  ((volume : Measure Plane).restrict (cell s.1)).prod μ

theorem measurable_markedPoint (s : Slot) : Measurable (fun ω => markedPoint ω s) :=
  (measurable_point s).prodMk (measurable_mark s)

theorem markedPoint_law (μ : Measure Inclination) [IsProbabilityMeasure μ] (s : Slot) :
    Measure.map (fun ω => markedPoint ω s) (rawLaw μ) = slotLaw μ s :=
  rawLaw_marked_point μ s

theorem markedPoint_pair_law (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s t : Slot) (hst : s ≠ t) :
    Measure.map (fun ω => (markedPoint ω s, markedPoint ω t)) (rawLaw μ) =
      (slotLaw μ s).prod (slotLaw μ t) := by
  have hi := (rawLaw_marked_points_independent μ).indepFun hst
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_markedPoint s).aemeasurable (measurable_markedPoint t).aemeasurable).mp hi
  simpa only [markedPoint_law] using he

theorem markedPoint_triple_law (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s t u : Slot) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    Measure.map (fun ω => ((markedPoint ω s, markedPoint ω t), markedPoint ω u)) (rawLaw μ) =
      ((slotLaw μ s).prod (slotLaw μ t)).prod (slotLaw μ u) := by
  have hi := (rawLaw_marked_points_independent μ).indepFun_prodMk
    (fun s => measurable_markedPoint s) s t u hsu htu
  have he := (indepFun_iff_map_prod_eq_prod_map_map
    ((measurable_markedPoint s).prodMk (measurable_markedPoint t)).aemeasurable
    (measurable_markedPoint u).aemeasurable).mp hi
  simpa only [markedPoint_pair_law μ s t hst, markedPoint_law] using he

/-- A genuine change of variables in a four-factor product, interleaving the factors. -/
theorem measurePreserving_shuffle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have h₁ := measurePreserving_prodAssoc α β (γ.prod δ)
  have h₂ := (MeasurePreserving.id α).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc β γ δ))
  have h₃ := (MeasurePreserving.id α).prod
    ((Measure.measurePreserving_swap (μ := β) (ν := γ)).prod (MeasurePreserving.id δ))
  have h₄ := (MeasurePreserving.id α).prod (measurePreserving_prodAssoc γ β δ)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc α γ (β.prod δ))
  convert h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))) using 1
  funext ⟨⟨a, b⟩, c, d⟩
  rfl

/-- Tonelli on a measurable event after an actual product-measure change of variables. -/
theorem null_of_measurePreserving_fibers {A B X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    (ν : Measure A) (η : Measure B) (ρ : Measure X)
    (f : A × B → X) (hf : MeasurePreserving f (ν.prod η) ρ)
    (E : Set X) (hE : MeasurableSet E)
    (hz : ∀ a, η {b | f (a, b) ∈ E} = 0) : ρ E = 0 := by
  rw [← hf.measure_preimage hE.nullMeasurableSet]
  exact Measure.measure_prod_null_of_ae_null (hE.preimage hf.measurable)
    (Filter.Eventually.of_forall hz)

/-- One marked point is null when every angular center fiber is volume-null. -/
theorem slotLaw_null_of_fixed_angles (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s : Slot) (E : Set Marked) (hE : MeasurableSet E)
    (hz : ∀ a, (volume : Measure Plane) {c | (c, a) ∈ E} = 0) : slotLaw μ s E = 0 := by
  let v : Measure Plane := (volume : Measure Plane).restrict (cell s.1)
  have hp : MeasurePreserving (Prod.swap : Inclination × Plane → Plane × Inclination)
      (μ.prod v) (v.prod μ) := Measure.measurePreserving_swap
  apply null_of_measurePreserving_fibers μ v (slotLaw μ s) Prod.swap hp E hE
  intro a
  exact le_antisymm (le_trans (Measure.restrict_le_self _) (le_of_eq (hz a))) bot_le

/-- Two marked points: the product rearrangement and restricted-center nullity are explicit. -/
theorem slotLaw_pair_null_of_fixed_angles (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s t : Slot) (E : Set (Marked × Marked)) (hE : MeasurableSet E)
    (hz : ∀ a b, ((volume : Measure Plane).prod volume)
      {v : Plane × Plane | ((v.1, a), (v.2, b)) ∈ E} = 0) :
    ((slotLaw μ s).prod (slotLaw μ t)) E = 0 := by
  let v₁ : Measure Plane := (volume : Measure Plane).restrict (cell s.1)
  let v₂ : Measure Plane := (volume : Measure Plane).restrict (cell t.1)
  let f : (Inclination × Inclination) × (Plane × Plane) → Marked × Marked :=
    fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2))
  have hp : MeasurePreserving f ((μ.prod μ).prod (v₁.prod v₂))
      ((slotLaw μ s).prod (slotLaw μ t)) := by
    have h := (measurePreserving_shuffle v₁ v₂ μ μ).comp
      (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := v₁.prod v₂))
    convert h using 1
    · funext ⟨⟨a, b⟩, c, d⟩; rfl
    · rfl
  apply null_of_measurePreserving_fibers (μ.prod μ) (v₁.prod v₂)
    ((slotLaw μ s).prod (slotLaw μ t)) f hp E hE
  intro a
  have hv : v₁.prod v₂ ≤ (volume : Measure Plane).prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  exact le_antisymm (le_trans (hv _) (le_of_eq (hz a.1 a.2))) bot_le

/-- Three marked points, grouped left-associatively in both center and angle triples. -/
theorem slotLaw_triple_null_of_fixed_angles (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s t u : Slot) (E : Set ((Marked × Marked) × Marked)) (hE : MeasurableSet E)
    (hz : ∀ a b c, (((volume : Measure Plane).prod volume).prod volume)
      {v : (Plane × Plane) × Plane | (((v.1.1, a), (v.1.2, b)), (v.2, c)) ∈ E} = 0) :
    (((slotLaw μ s).prod (slotLaw μ t)).prod (slotLaw μ u)) E = 0 := by
  let v₁ : Measure Plane := (volume : Measure Plane).restrict (cell s.1)
  let v₂ : Measure Plane := (volume : Measure Plane).restrict (cell t.1)
  let v₃ : Measure Plane := (volume : Measure Plane).restrict (cell u.1)
  let f : ((Inclination × Inclination) × Inclination) × ((Plane × Plane) × Plane) →
      (Marked × Marked) × Marked := fun p =>
        (((p.2.1.1, p.1.1.1), (p.2.1.2, p.1.1.2)), (p.2.2, p.1.2))
  have hp : MeasurePreserving f (((μ.prod μ).prod μ).prod ((v₁.prod v₂).prod v₃))
      (((slotLaw μ s).prod (slotLaw μ t)).prod (slotLaw μ u)) := by
    have h₁ := (measurePreserving_shuffle (v₁.prod v₂) v₃ (μ.prod μ) μ).comp
      (Measure.measurePreserving_swap (μ := (μ.prod μ).prod μ)
        (ν := (v₁.prod v₂).prod v₃))
    haveI : SFinite v₃ := inferInstance
    haveI : SFinite (v₃.prod μ) := Measure.prod.instSFinite
    have h₂ := (measurePreserving_shuffle v₁ v₂ μ μ).prod (MeasurePreserving.id (v₃.prod μ))
    convert h₂.comp h₁ using 1
    · funext ⟨⟨⟨a, b⟩, c⟩, ⟨⟨d, e⟩, g⟩⟩; rfl
    · rfl
  apply null_of_measurePreserving_fibers ((μ.prod μ).prod μ) ((v₁.prod v₂).prod v₃)
    (((slotLaw μ s).prod (slotLaw μ t)).prod (slotLaw μ u)) f hp E hE
  intro a
  have hv : (v₁.prod v₂).prod v₃ ≤ ((volume : Measure Plane).prod volume).prod volume :=
    Measure.prod_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      Measure.restrict_le_self
  exact le_antisymm (le_trans (hv _) (le_of_eq (hz a.1.1 a.1.2 a.2))) bot_le

/-- An arbitrary fixed point lies on a fixed candidate segment with probability zero. -/
theorem raw_incident_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) (s : Slot) (x : Plane) :
    rawLaw μ {ω | incident ε hε (markedPoint ω s) x} = 0 := by
  let E : Set Marked := {p | incident ε hε p x}
  have hE : MeasurableSet E := measurableSet_incident ε hε x
  change rawLaw μ ((fun ω => markedPoint ω s) ⁻¹' E) = 0
  rw [← Measure.map_apply (measurable_markedPoint s) hE, markedPoint_law]
  apply slotLaw_null_of_fixed_angles μ s E hE
  intro a
  exact volume_incident_fixed_angle ε hε a x

/-- The true pair-degeneracy event is null for any two distinct candidate slots. -/
theorem raw_pairBad_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) (s t : Slot) (hst : s ≠ t) :
    rawLaw μ {ω | Q32.PairDegeneracy.pairBad ε hε (markedPoint ω s) (markedPoint ω t)} = 0 := by
  let E : Set (Marked × Marked) := {p | Q32.PairDegeneracy.pairBad ε hε p.1 p.2}
  have hE : MeasurableSet E := Q32.PairDegeneracy.measurableSet_pairBad ε hε
  change rawLaw μ ((fun ω => (markedPoint ω s, markedPoint ω t)) ⁻¹' E) = 0
  rw [← Measure.map_apply ((measurable_markedPoint s).prodMk (measurable_markedPoint t)) hE,
    markedPoint_pair_law μ s t hst]
  apply slotLaw_pair_null_of_fixed_angles μ s t E hE
  intro a b
  exact Q32.PairDegeneracy.volume_pairBad_fixed_angles ε hε a b

/-- The true common-point event is null for any three distinct candidate slots. -/
theorem raw_tripleHit_null (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) (s t u : Slot) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    rawLaw μ {ω | Q32.TripleDegeneracy.tripleHit ε hε
      ((markedPoint ω s, markedPoint ω t), markedPoint ω u)} = 0 := by
  let E : Set ((Marked × Marked) × Marked) := {p | Q32.TripleDegeneracy.tripleHit ε hε p}
  have hE : MeasurableSet E := Q32.TripleDegeneracy.measurableSet_tripleHit ε hε
  change rawLaw μ ((fun ω => ((markedPoint ω s, markedPoint ω t), markedPoint ω u)) ⁻¹' E) = 0
  rw [← Measure.map_apply (((measurable_markedPoint s).prodMk (measurable_markedPoint t)).prodMk
    (measurable_markedPoint u)) hE, markedPoint_triple_law μ s t u hst hsu htu]
  apply slotLaw_triple_null_of_fixed_angles μ s t u E hE
  intro a b c
  exact Q32.TripleDegeneracy.volume_tripleHit_fixed_angles ε hε a b c

end Q32.CandidateNullTransfer

#print axioms Q32.CandidateNullTransfer.markedPoint
#print axioms Q32.CandidateNullTransfer.slotLaw
#print axioms Q32.CandidateNullTransfer.measurable_markedPoint
#print axioms Q32.CandidateNullTransfer.markedPoint_law
#print axioms Q32.CandidateNullTransfer.markedPoint_pair_law
#print axioms Q32.CandidateNullTransfer.markedPoint_triple_law
#print axioms Q32.CandidateNullTransfer.measurePreserving_shuffle
#print axioms Q32.CandidateNullTransfer.null_of_measurePreserving_fibers
#print axioms Q32.CandidateNullTransfer.slotLaw_null_of_fixed_angles
#print axioms Q32.CandidateNullTransfer.slotLaw_pair_null_of_fixed_angles
#print axioms Q32.CandidateNullTransfer.slotLaw_triple_null_of_fixed_angles
#print axioms Q32.CandidateNullTransfer.raw_incident_null
#print axioms Q32.CandidateNullTransfer.raw_pairBad_null
#print axioms Q32.CandidateNullTransfer.raw_tripleHit_null
