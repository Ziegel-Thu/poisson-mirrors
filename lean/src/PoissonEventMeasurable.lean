import BilliardMeasurable
import ActiveSlotMatching
import RotationGeometry
import ConfigurationEventUnbounded
import ConfigurationEventSelection
import BilliardRawEvents

/-!
Canonical configuration events are fixed by the concrete raw model, not arbitrary
measurable factors. Outside the set of actual counting measures they are false.
Representability and the unbounded-component event have separate proved Borel
constructions. Dynamic events descend through a proved measurable Raw selector
and representative independence; their remaining proof dependencies are exactly
those of the concrete Raw recursion. All pre-existing joint-event signatures
and the existential Raw definitions are preserved.
-/
noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.SModel

abbrev MarkedConfiguration := Measure PoissonModel.Marked

/-- Actual representability, with multiplicity, not an assumed configuration tag. -/
def configurationRepresentable (η : MarkedConfiguration) : Prop :=
  ∃ ω : PoissonModel.Raw, PoissonModel.counting ω = η

def configurationRegular (ε : ℝ) (hε : 0 < ε)
    (η : MarkedConfiguration) (z : Phase) : Prop :=
  ∃ ω : PoissonModel.Raw, PoissonModel.counting ω = η ∧
    Billiard.RegularInitial (RandomBilliard.environment ε hε ω) z

def configurationEscape (ε : ℝ) (hε : 0 < ε)
    (η : MarkedConfiguration) (z : Phase) : Prop :=
  ∃ ω : PoissonModel.Raw, PoissonModel.counting ω = η ∧
    Billiard.TrueEscape (RandomBilliard.environment ε hε ω) z

def configurationUnbounded (ε : ℝ) (hε : 0 < ε)
    (η : MarkedConfiguration) (x : Plane) : Prop :=
  ∃ ω : PoissonModel.Raw, PoissonModel.counting ω = η ∧
    InUnboundedComponent (RandomBilliard.environment ε hε ω) x

/-- Canonical badness includes all failures of TrueEscape on an unbounded component. -/
def configurationBad (ε : ℝ) (hε : 0 < ε)
    (η : MarkedConfiguration) (z : Phase) : Prop :=
  configurationUnbounded ε hε η z.1 ∧ ¬ configurationEscape ε hε η z

@[simp] theorem counting_representable (ω : PoissonModel.Raw) :
    configurationRepresentable (PoissonModel.counting ω) := ⟨ω, rfl⟩

/-- The outside-representation convention is explicit on all ambient measures. -/
theorem configuration_events_false_of_unrepresentable
    (ε : ℝ) (hε : 0 < ε) (η : MarkedConfiguration) (z : Phase)
    (hη : ¬ configurationRepresentable η) :
    ¬ configurationRegular ε hε η z ∧ ¬ configurationEscape ε hε η z ∧
      ¬ configurationUnbounded ε hε η z.1 ∧ ¬ configurationBad ε hε η z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ω, hω, _⟩
    exact hη ⟨ω, hω⟩
  · rintro ⟨ω, hω, _⟩
    exact hη ⟨ω, hω⟩
  · rintro ⟨ω, hω, _⟩
    exact hη ⟨ω, hω⟩
  · rintro ⟨⟨ω, hω, _⟩, _⟩
    exact hη ⟨ω, hω⟩

/-- Not automatic from the image/existential definition. -/
theorem configuration_representable_measurable :
    MeasurableSet {η : MarkedConfiguration | configurationRepresentable η} := by
  exact ConfigurationEventRepresentation.measurableSet_representable

theorem configuration_unbounded_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : MarkedConfiguration × Plane |
      configurationUnbounded ε hε p.1 p.2} := by
  exact ConfigurationEventUnbounded.measurableSet_exists_raw_unbounded ε hε

/-- A prescribed equal-counting representative needs its own slot equivalence;
it does not follow merely by choosing some identity re-binning representative. -/
theorem activeSlot_equiv_of_counting_eq (ω ω' : PoissonModel.Raw)
    (h : PoissonModel.counting ω = PoissonModel.counting ω') :
    ∃ e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω',
      (∀ s, PoissonModel.point ω' (e s).val = PoissonModel.point ω s.val) ∧
      (∀ s, PoissonModel.mark ω' (e s).val = PoissonModel.mark ω s.val) := by
  obtain ⟨e, he⟩ := ActiveSlotMatching.activeSlot_matching ω ω' h
  exact ⟨e, fun s => congrArg (fun p : PoissonModel.Marked => p.1) (he s),
    fun s => congrArg (fun p : PoissonModel.Marked => p.2) (he s)⟩

/-- Equal counting measures yield zero-angle geometric matching via the given
slot-equivalence bridge. This reuses the independent low-level geometry module;
it never imports the RotationTransfer module or config-law assembly. -/
theorem mirrorRotation_zero_of_counting_eq (ε : ℝ) (hε : 0 < ε)
    (ω ω' : PoissonModel.Raw) (h : PoissonModel.counting ω = PoissonModel.counting ω') :
    Nonempty (RotationGeometry.MirrorRotation
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') 0) := by
  obtain ⟨e, hp, hm⟩ := activeSlot_equiv_of_counting_eq ω ω' h
  refine ⟨RotationGeometry.mirrorRotation_of_slot_transport ε hε ω ω' 0 e ?_ ?_⟩
  · intro s
    simpa only [RotationGeometry.planeRotation_zero] using hp s
  · intro s
    simpa only [RotationGeometry.directionInclination_zero, add_zero] using hm s

/-- The canonical event is the Borel descent of the actual countable recursion.
The measurable section retains all multiplicities and the original existential
Raw definition, including false on unrepresentable configurations. -/
theorem configuration_regular_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : MarkedConfiguration × Phase |
      configurationRegular ε hε p.1 p.2} := by
  refine ConfigurationEventSelection.measurableSet_descended_event
    (fun ω z => Billiard.RegularInitial (RandomBilliard.environment ε hε ω) z)
    (BilliardRawEvents.measurableSet_regular ε hε) ?_
  intro ω ω' hcount z
  obtain ⟨hzero⟩ := mirrorRotation_zero_of_counting_eq ε hε ω ω' hcount
  have hiff := Q32.RotationTransfer.regular_rotate_iff
    (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') 0 hzero z
  simpa only [RotationGeometry.rotatePhase, RotationGeometry.planeRotation_zero,
    add_zero, Prod.eta] using hiff.symm

theorem configuration_escape_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : MarkedConfiguration × Phase |
      configurationEscape ε hε p.1 p.2} := by
  refine ConfigurationEventSelection.measurableSet_descended_event
    (fun ω z => Billiard.TrueEscape (RandomBilliard.environment ε hε ω) z)
    (BilliardRawEvents.measurableSet_escape ε hε) ?_
  intro ω ω' hcount z
  obtain ⟨hzero⟩ := mirrorRotation_zero_of_counting_eq ε hε ω ω' hcount
  have hiff := Q32.RotationTransfer.trueEscape_rotate_iff
    (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') 0 hzero z
  simpa only [RotationGeometry.rotatePhase, RotationGeometry.planeRotation_zero,
    add_zero, Prod.eta] using hiff.symm

/-- Representative independence is composed from zero-angle geometric matching,
not assumed as an arbitrary measurable predicate on configurations. -/
theorem regular_configuration_pullback (ε : ℝ) (hε : 0 < ε)
    (ω : PoissonModel.Raw) (z : Phase) :
    configurationRegular ε hε (PoissonModel.counting ω) z ↔
      Billiard.RegularInitial (RandomBilliard.environment ε hε ω) z := by
  constructor
  · rintro ⟨ω', hcount, hz⟩
    obtain ⟨hzero⟩ := mirrorRotation_zero_of_counting_eq ε hε ω ω' hcount.symm
    have hiff := Q32.RotationTransfer.regular_rotate_iff
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') 0 hzero z
    apply hiff.mp
    simpa only [RotationGeometry.rotatePhase, RotationGeometry.planeRotation_zero,
      add_zero, Prod.eta] using hz
  · intro hz
    exact ⟨ω, rfl, hz⟩

theorem escape_configuration_pullback (ε : ℝ) (hε : 0 < ε)
    (ω : PoissonModel.Raw) (z : Phase) :
    configurationEscape ε hε (PoissonModel.counting ω) z ↔
      Billiard.TrueEscape (RandomBilliard.environment ε hε ω) z := by
  constructor
  · rintro ⟨ω', hcount, hz⟩
    obtain ⟨hzero⟩ := mirrorRotation_zero_of_counting_eq ε hε ω ω' hcount.symm
    have hiff := Q32.RotationTransfer.trueEscape_rotate_iff
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') 0 hzero z
    apply hiff.mp
    simpa only [RotationGeometry.rotatePhase, RotationGeometry.planeRotation_zero,
      add_zero, Prod.eta] using hz
  · intro hz
    exact ⟨ω, rfl, hz⟩

theorem unbounded_configuration_pullback (ε : ℝ) (hε : 0 < ε)
    (ω : PoissonModel.Raw) (x : Plane) :
    configurationUnbounded ε hε (PoissonModel.counting ω) x ↔
      InUnboundedComponent (RandomBilliard.environment ε hε ω) x := by
  constructor
  · rintro ⟨ω', hcount, hx⟩
    obtain ⟨hzero⟩ := mirrorRotation_zero_of_counting_eq ε hε ω ω' hcount.symm
    have hiff := RotationGeometry.unbounded_rotate
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') 0 hzero x
    apply hiff.mp
    simpa only [RotationGeometry.planeRotation_zero] using hx
  · intro hx
    exact ⟨ω, rfl, hx⟩

theorem bad_configuration_pullback (ε : ℝ) (hε : 0 < ε)
    (ω : PoissonModel.Raw) (z : Phase) :
    configurationBad ε hε (PoissonModel.counting ω) z ↔
      RandomBilliard.badPhase ε hε ω z := by
  change (configurationUnbounded ε hε (PoissonModel.counting ω) z.1 ∧
    ¬ configurationEscape ε hε (PoissonModel.counting ω) z) ↔ _
  rw [unbounded_configuration_pullback, escape_configuration_pullback]
  rfl

theorem configuration_bad_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : MarkedConfiguration × Phase |
      configurationBad ε hε p.1 p.2} := by
  have hu : MeasurableSet {p : MarkedConfiguration × Phase |
      configurationUnbounded ε hε p.1 p.2.1} :=
    (configuration_unbounded_measurable ε hε).preimage
      (measurable_fst.prodMk measurable_snd.fst)
  exact hu.inter (configuration_escape_measurable ε hε).compl

theorem regular_phase_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : PoissonModel.Raw × Phase |
      Billiard.RegularInitial (RandomBilliard.environment ε hε p.1) p.2} := by
  have hm := (configuration_regular_measurable ε hε).preimage
    ((PoissonModel.measurable_counting.comp measurable_fst).prodMk measurable_snd)
  change MeasurableSet {p : PoissonModel.Raw × Phase |
    configurationRegular ε hε (PoissonModel.counting p.1) p.2} at hm
  have heq : {p : PoissonModel.Raw × Phase |
      Billiard.RegularInitial (RandomBilliard.environment ε hε p.1) p.2} =
      {p | configurationRegular ε hε (PoissonModel.counting p.1) p.2} := by
    ext p
    exact (regular_configuration_pullback ε hε p.1 p.2).symm
  rw [heq]
  exact hm

/-- Frozen Raw signature, now composed through the precise canonical bridge. -/
theorem escape_phase_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : PoissonModel.Raw × Phase |
      Billiard.TrueEscape (RandomBilliard.environment ε hε p.1) p.2} := by
  have hm := (configuration_escape_measurable ε hε).preimage
    ((PoissonModel.measurable_counting.comp measurable_fst).prodMk measurable_snd)
  change MeasurableSet {p : PoissonModel.Raw × Phase |
    configurationEscape ε hε (PoissonModel.counting p.1) p.2} at hm
  have heq : {p : PoissonModel.Raw × Phase |
      Billiard.TrueEscape (RandomBilliard.environment ε hε p.1) p.2} =
      {p | configurationEscape ε hε (PoissonModel.counting p.1) p.2} := by
    ext p
    exact (escape_configuration_pullback ε hε p.1 p.2).symm
  rw [heq]
  exact hm

/-- Frozen joint spatial signature, independently composed, not inferred from
an unproved event equivalence. -/
theorem unbounded_position_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : PoissonModel.Raw × Plane |
      InUnboundedComponent (RandomBilliard.environment ε hε p.1) p.2} := by
  have hm := (configuration_unbounded_measurable ε hε).preimage
    ((PoissonModel.measurable_counting.comp measurable_fst).prodMk measurable_snd)
  change MeasurableSet {p : PoissonModel.Raw × Plane |
    configurationUnbounded ε hε (PoissonModel.counting p.1) p.2} at hm
  have heq : {p : PoissonModel.Raw × Plane |
      InUnboundedComponent (RandomBilliard.environment ε hε p.1) p.2} =
      {p | configurationUnbounded ε hε (PoissonModel.counting p.1) p.2} := by
    ext p
    exact (unbounded_configuration_pullback ε hε p.1 p.2).symm
  rw [heq]
  exact hm

/-- Joint badness is composed from actual spatial/dynamical events. -/
theorem bad_phase_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : PoissonModel.Raw × Phase |
      RandomBilliard.badPhase ε hε p.1 p.2} := by
  have hu : MeasurableSet {p : PoissonModel.Raw × Phase |
      InUnboundedComponent (RandomBilliard.environment ε hε p.1) p.2.1} :=
    (unbounded_position_measurable ε hε).preimage
      (measurable_fst.prodMk measurable_snd.fst)
  exact hu.inter (escape_phase_measurable ε hε).compl

#print axioms Q32.SModel.configuration_events_false_of_unrepresentable
#print axioms Q32.SModel.activeSlot_equiv_of_counting_eq
#print axioms Q32.SModel.mirrorRotation_zero_of_counting_eq
#print axioms Q32.SModel.unbounded_configuration_pullback
#print axioms Q32.SModel.bad_configuration_pullback
#print axioms Q32.SModel.escape_phase_measurable
#print axioms Q32.SModel.unbounded_position_measurable

end Q32.SModel
