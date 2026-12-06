import BilliardRawContactWindow
import FoundationSegmentGeometry

/-!
# Ordinary contact and the actual chosen mirror slot

The variable active-slot subtype is encoded in the fixed countable `Slot`
space. Existence and the selected slot are proved measurable from the exact
relative-interior, uniqueness and transversality predicates. Coincident
marked points are not collapsed.
-/

noncomputable section
set_option maxHeartbeats 300000
open Set MeasureTheory
open scoped Classical

namespace Q32.BilliardRawContact
open Billiard PoissonModel

theorem mem_relativeInterior_iff (ε : ℝ) (hε : 0 < ε) (m : Marked) (x : Plane) :
    x ∈ (SegmentIncidence.segmentAt ε hε m).relativeInterior ↔
      x ∈ (SegmentIncidence.segmentAt ε hε m).carrier ∧
        x ≠ SegmentIncidence.endpointMinus ε m ∧ x ≠ SegmentIncidence.endpointPlus ε m := by
  let a := SegmentIncidence.endpointMinus ε m
  let b := SegmentIncidence.endpointPlus ε m
  have hab : a ≠ b := foundationSegment_endpointsAt_ne m.1 ε
    (SegmentIncidence.angleRep m.2) hε
  have hi : (SegmentIncidence.segmentAt ε hε m).relativeInterior = openSegment ℝ a b := by
    rw [Segment.relativeInterior_of_angle _ (SegmentIncidence.angleRep m.2)
      (SegmentIncidence.coe_angleRep m.2)]
    rfl
  have hc : (SegmentIncidence.segmentAt ε hε m).carrier = segment ℝ a b := by
    rw [Segment.carrier_of_angle _ (SegmentIncidence.angleRep m.2)
      (SegmentIncidence.coe_angleRep m.2)]
    rfl
  rw [hi, hc]
  constructor
  · intro hx
    refine ⟨openSegment_subset_segment ℝ a b hx, ?_, ?_⟩
    · intro he; subst x
      exact hab (left_mem_openSegment_iff.mp hx)
    · intro he; subst x
      exact hab (right_mem_openSegment_iff.mp hx)
  · rintro ⟨hx, hxa, hxb⟩
    exact mem_openSegment_of_ne_left_right hxa.symm hxb.symm hx

theorem measurableSet_relativeInterior (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Marked × Plane |
      q.2 ∈ (SegmentIncidence.segmentAt ε hε q.1).relativeInterior} := by
  simp_rw [mem_relativeInterior_iff]
  exact (SegmentIncidence.measurableSet_incident_joint ε hε).inter
    (((measurableSet_eq_fun measurable_snd
      ((SegmentIncidence.measurable_endpointMinus ε).comp measurable_fst)).compl).inter
      ((measurableSet_eq_fun measurable_snd
        ((SegmentIncidence.measurable_endpointPlus ε).comp measurable_fst)).compl))

def slotOrdinary (ε : ℝ) (hε : 0 < ε) (q : Raw × Phase) (s : Slot) : Prop :=
  active q.1 s ∧
    q.2.1 ∈ (SegmentIncidence.segmentAt ε hε (point q.1 s, mark q.1 s)).relativeInterior ∧
      (∀ r : Slot, r ≠ s → active q.1 r →
        q.2.1 ∉ (SegmentIncidence.segmentAt ε hε (point q.1 r, mark q.1 r)).carrier) ∧
      NonTangent (mark q.1 s) q.2.2

theorem slotOrdinary_iff (ε : ℝ) (hε : 0 < ε) (q : Raw × Phase) (s : Slot) :
    slotOrdinary ε hε q s ↔ ∃ hs : active q.1 s,
      OrdinaryContact (RandomBilliard.environment ε hε q.1) q.2.1 q.2.2 ⟨s, hs⟩ := by
  constructor
  · rintro ⟨hs, hi, hu, ht⟩
    refine ⟨hs, hi, ?_, ht⟩
    intro r hr
    exact hu r.val (fun he => hr (Subtype.ext he)) r.property
  · rintro ⟨hs, hi, hu, ht⟩
    refine ⟨hs, hi, ?_, ht⟩
    intro r hrs hr
    exact hu ⟨r, hr⟩ (fun he => hrs (congrArg Subtype.val he))

theorem measurableSet_carrier_precomp (ε : ℝ) (hε : 0 < ε)
    {A : Type*} [MeasurableSpace A] {m : A → Marked} {x : A → Plane}
    (hm : Measurable m) (hx : Measurable x) :
    MeasurableSet {a | x a ∈ (SegmentIncidence.segmentAt ε hε (m a)).carrier} := by
  exact (SegmentIncidence.measurableSet_incident_joint ε hε).preimage (hm.prodMk hx)

theorem measurableSet_relativeInterior_precomp (ε : ℝ) (hε : 0 < ε)
    {A : Type*} [MeasurableSpace A] {m : A → Marked} {x : A → Plane}
    (hm : Measurable m) (hx : Measurable x) :
    MeasurableSet {a | x a ∈ (SegmentIncidence.segmentAt ε hε (m a)).relativeInterior} := by
  exact (measurableSet_relativeInterior ε hε).preimage (hm.prodMk hx)

theorem measurableSet_slotCarrier (ε : ℝ) (hε : 0 < ε) (s : Slot) :
    MeasurableSet {q : Raw × Phase |
      q.2.1 ∈ (SegmentIncidence.segmentAt ε hε (point q.1 s, mark q.1 s)).carrier} := by
  exact measurableSet_carrier_precomp ε hε
    (m := fun q : Raw × Phase => (point q.1 s, mark q.1 s))
    (x := fun q : Raw × Phase => q.2.1)
    (((measurable_point s).comp measurable_fst).prodMk
      ((measurable_mark s).comp measurable_fst)) measurable_snd.fst

theorem measurableSet_slotOrdinary (ε : ℝ) (hε : 0 < ε) (s : Slot) :
    MeasurableSet {q : Raw × Phase | slotOrdinary ε hε q s} := by
  have hinterior : MeasurableSet {q : Raw × Phase |
      q.2.1 ∈ (SegmentIncidence.segmentAt ε hε (point q.1 s, mark q.1 s)).relativeInterior} :=
    measurableSet_relativeInterior_precomp ε hε
      (m := fun q : Raw × Phase => (point q.1 s, mark q.1 s))
      (x := fun q : Raw × Phase => q.2.1)
      (((measurable_point s).comp measurable_fst).prodMk
        ((measurable_mark s).comp measurable_fst)) measurable_snd.fst
  have hother : MeasurableSet {q : Raw × Phase | ∀ r : Slot, r ≠ s → active q.1 r →
      q.2.1 ∉ (SegmentIncidence.segmentAt ε hε (point q.1 r, mark q.1 r)).carrier} := by
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro r
    by_cases hrs : r ≠ s
    · have hu : MeasurableSet {q : Raw × Phase | ¬ active q.1 r ∨
          q.2.1 ∉ (SegmentIncidence.segmentAt ε hε (point q.1 r, mark q.1 r)).carrier} :=
        ((measurableSet_active r).preimage measurable_fst).compl.union
          (measurableSet_slotCarrier ε hε r).compl
      simpa [hrs, imp_iff_not_or] using hu
    · simp [hrs]
  have htransverse : MeasurableSet {q : Raw × Phase | NonTangent (mark q.1 s) q.2.2} :=
    (measurableSet_eq_fun (measurable_directionInclination.comp measurable_snd.snd)
      ((measurable_mark s).comp measurable_fst)).compl
  exact ((measurableSet_active s).preimage measurable_fst).inter
    (hinterior.inter (hother.inter htransverse))

def hasOrdinary (ε : ℝ) (hε : 0 < ε) (q : Raw × Phase) : Prop :=
  ∃ i : (RandomBilliard.environment ε hε q.1).Index,
    OrdinaryContact (RandomBilliard.environment ε hε q.1) q.2.1 q.2.2 i

theorem hasOrdinary_iff_slots (ε : ℝ) (hε : 0 < ε) (q : Raw × Phase) :
    hasOrdinary ε hε q ↔ ∃ s : Slot, slotOrdinary ε hε q s := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, (slotOrdinary_iff ε hε q i.val).mpr ⟨i.property, hi⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨ha, hi⟩ := (slotOrdinary_iff ε hε q s).mp hs
    exact ⟨⟨s, ha⟩, hi⟩

theorem measurableSet_hasOrdinary (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Phase | hasOrdinary ε hε q} := by
  simp_rw [hasOrdinary_iff_slots, Set.setOf_exists]
  exact MeasurableSet.iUnion fun s => measurableSet_slotOrdinary ε hε s

def ordinarySlot (ε : ℝ) (hε : 0 < ε)
    (p : {q : Raw × Phase // hasOrdinary ε hε q}) : Slot :=
  (Classical.choose p.property).val

theorem ordinarySlot_eq_iff (ε : ℝ) (hε : 0 < ε)
    (p : {q : Raw × Phase // hasOrdinary ε hε q}) (s : Slot) :
    ordinarySlot ε hε p = s ↔ slotOrdinary ε hε p.val s := by
  constructor
  · intro he
    have hs : slotOrdinary ε hε p.val (ordinarySlot ε hε p) :=
      (slotOrdinary_iff ε hε p.val _).mpr
        ⟨(Classical.choose p.property).property, Classical.choose_spec p.property⟩
    rwa [he] at hs
  · intro hs
    obtain ⟨ha, hi⟩ := (slotOrdinary_iff ε hε p.val s).mp hs
    exact congrArg Subtype.val (ordinaryContact_unique (Classical.choose_spec p.property) hi)

theorem measurable_ordinarySlot (ε : ℝ) (hε : 0 < ε) :
    Measurable (ordinarySlot ε hε) := by
  apply measurable_to_countable'
  intro s
  have heq : ordinarySlot ε hε ⁻¹' {s} =
      Subtype.val ⁻¹' {q : Raw × Phase | slotOrdinary ε hε q s} := by
    ext p
    exact ordinarySlot_eq_iff ε hε p s
  rw [heq]
  exact (measurableSet_slotOrdinary ε hε s).preimage measurable_subtype_coe

def ordinaryInclination (ε : ℝ) (hε : 0 < ε)
    (p : {q : Raw × Phase // hasOrdinary ε hε q}) : Inclination :=
  mark p.val.1 (ordinarySlot ε hε p)

theorem measurable_ordinaryInclination (ε : ℝ) (hε : 0 < ε) :
    Measurable (ordinaryInclination ε hε) := by
  have hm : Measurable (fun q : Raw × Slot => mark q.1 q.2) :=
    measurable_from_prod_countable_left fun s => measurable_mark s
  exact hm.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
    (measurable_ordinarySlot ε hε))

#print axioms Q32.BilliardRawContact.measurableSet_hasOrdinary
#print axioms Q32.BilliardRawContact.measurable_ordinaryInclination

end Q32.BilliardRawContact
