import BilliardMeasurable
import ConfigurationEventIncidence
import BilliardRawContactFirst
import BilliardRawContactOrdinary

/-!
# Measurability of the actual Raw first-contact recursion

The state sigma algebra is the product sigma algebra on its existing clock,
pose and four-valued status fields. The single-step obligation is separated
from the induction, including all invalid, singular and absorbing cases.
-/

noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal Classical

namespace Q32.Billiard

instance statusMeasurableSpace : MeasurableSpace Status := ⊤
instance statusDiscreteMeasurableSpace : DiscreteMeasurableSpace Status := ⟨fun _ => trivial⟩

def flightStateCoordinates : FlightState ≃ ℝ≥0 × Phase × Status where
  toFun s := (s.clock, s.pose, s.status)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

instance flightStateMeasurableSpace : MeasurableSpace FlightState :=
  MeasurableSpace.comap flightStateCoordinates inferInstance

theorem measurable_flightStateCoordinates : Measurable flightStateCoordinates :=
  comap_measurable _

theorem measurable_clock : Measurable FlightState.clock :=
  measurable_fst.comp measurable_flightStateCoordinates

theorem measurable_pose : Measurable FlightState.pose :=
  measurable_fst.comp (measurable_snd.comp measurable_flightStateCoordinates)

theorem measurable_status : Measurable FlightState.status :=
  measurable_snd.comp (measurable_snd.comp measurable_flightStateCoordinates)

theorem measurable_mk_state {A : Type*} [MeasurableSpace A]
    {clock : A → ℝ≥0} {pose : A → Phase} {status : A → Status}
    (hc : Measurable clock) (hp : Measurable pose) (hs : Measurable status) :
    Measurable (fun a => (⟨clock a, pose a, status a⟩ : FlightState)) := by
  exact measurable_comap_iff.mpr (hc.prodMk (hp.prodMk hs))

end Q32.Billiard

namespace Q32.BilliardRaw
open Billiard PoissonModel

theorem measurableSet_vacant (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × Phase |
      q.2.1 ∈ (RandomBilliard.environment ε hε q.1).vacant} := by
  exact (ConfigurationEventIncidence.measurableSet_environment_mirrors_joint ε hε).compl.preimage
    (measurable_fst.prodMk measurable_snd.fst)

theorem measurable_initialState (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun q : Raw × Phase =>
      initialState (RandomBilliard.environment ε hε q.1) q.2) := by
  exact Measurable.ite (measurableSet_vacant ε hε)
    (measurable_mk_state measurable_const measurable_snd measurable_const)
    (measurable_mk_state measurable_const measurable_snd measurable_const)

def stateRay (q : Raw × FlightState) : Raw × Phase := (q.1, q.2.pose)

theorem measurable_stateRay : Measurable stateRay :=
  measurable_fst.prodMk (measurable_pose.comp measurable_snd)

def hasFirstState (ε : ℝ) (hε : 0 < ε) (q : Raw × FlightState) : Prop :=
  ∃ τ, FirstContact (RandomBilliard.environment ε hε q.1) q.2.pose τ

abbrev FirstState (ε : ℝ) (hε : 0 < ε) :=
  {q : Raw × FlightState // hasFirstState ε hε q}

theorem measurableSet_hasFirstState (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {q : Raw × FlightState | hasFirstState ε hε q} :=
  (BilliardRawContact.measurableSet_exists_firstContact ε hε).preimage measurable_stateRay

def contactTime (ε : ℝ) (hε : 0 < ε) (q : FirstState ε hε) : ℝ :=
  BilliardRawContact.firstTime ε hε ⟨stateRay q.val, q.property⟩

theorem measurable_contactTime (ε : ℝ) (hε : 0 < ε) :
    Measurable (contactTime ε hε) :=
  (BilliardRawContact.measurable_firstTime ε hε).comp
    ((measurable_stateRay.comp measurable_subtype_coe).subtype_mk)

def contactClock (ε : ℝ) (hε : 0 < ε) (q : FirstState ε hε) : ℝ≥0 :=
  q.val.2.clock + ⟨contactTime ε hε q, (Classical.choose_spec q.property).1.le⟩

def contactPhase (ε : ℝ) (hε : 0 < ε) (q : FirstState ε hε) : Phase :=
  (ray q.val.2.pose (contactTime ε hε q), q.val.2.pose.2)

def contactRawPhase (ε : ℝ) (hε : 0 < ε) (q : FirstState ε hε) : Raw × Phase :=
  (q.val.1, contactPhase ε hε q)

theorem measurable_contactClock (ε : ℝ) (hε : 0 < ε) :
    Measurable (contactClock ε hε) :=
  (measurable_clock.comp (measurable_snd.comp measurable_subtype_coe)).add
    (measurable_contactTime ε hε).subtype_mk

theorem measurable_contactPhase (ε : ℝ) (hε : 0 < ε) :
    Measurable (contactPhase ε hε) := by
  have hp : Measurable (fun q : FirstState ε hε => q.val.2.pose) :=
    measurable_pose.comp (measurable_snd.comp measurable_subtype_coe)
  exact (BilliardRawContact.measurable_ray.comp
    (hp.prodMk (measurable_contactTime ε hε))).prodMk hp.snd

theorem measurable_contactRawPhase (ε : ℝ) (hε : 0 < ε) :
    Measurable (contactRawPhase ε hε) :=
  (measurable_fst.comp measurable_subtype_coe).prodMk (measurable_contactPhase ε hε)

/-- Exact ordinary/singular branch after the chosen first contact. -/
def afterContact (ε : ℝ) (hε : 0 < ε) (q : FirstState ε hε) : FlightState :=
  if hi : BilliardRawContact.hasOrdinary ε hε (contactRawPhase ε hε q) then
    ⟨contactClock ε hε q,
      ((contactPhase ε hε q).1,
        reflect (BilliardRawContact.ordinaryInclination ε hε ⟨contactRawPhase ε hε q, hi⟩)
          (contactPhase ε hε q).2), .live⟩
  else
    ⟨contactClock ε hε q, contactPhase ε hε q, .singular⟩

theorem measurable_afterContact (ε : ℝ) (hε : 0 < ε) :
    Measurable (afterContact ε hε) := by
  unfold afterContact
  refine Measurable.dite
    (s := {q : FirstState ε hε |
      BilliardRawContact.hasOrdinary ε hε (contactRawPhase ε hε q)})
    (f := fun q => (⟨contactClock ε hε q.val,
      ((contactPhase ε hε q.val).1,
        reflect (BilliardRawContact.ordinaryInclination ε hε
          ⟨contactRawPhase ε hε q.val, q.property⟩) (contactPhase ε hε q.val).2),
      .live⟩ : FlightState))
    (g := fun q => (⟨contactClock ε hε q.val, contactPhase ε hε q.val,
      .singular⟩ : FlightState)) ?_ ?_ ?_
  · have hi : Measurable (fun q : {q : FirstState ε hε //
          BilliardRawContact.hasOrdinary ε hε (contactRawPhase ε hε q)} =>
        BilliardRawContact.ordinaryInclination ε hε
          ⟨contactRawPhase ε hε q.val, q.property⟩) :=
      (BilliardRawContact.measurable_ordinaryInclination ε hε).comp
        ((measurable_contactRawPhase ε hε).comp measurable_subtype_coe).subtype_mk
    exact measurable_mk_state
      ((measurable_contactClock ε hε).comp measurable_subtype_coe)
      ((((measurable_contactPhase ε hε).fst).comp measurable_subtype_coe).prodMk
        (BilliardRawContact.measurable_reflect.comp
          (hi.prodMk (((measurable_contactPhase ε hε).snd).comp measurable_subtype_coe))))
      measurable_const
  · exact measurable_mk_state
      ((measurable_contactClock ε hε).comp measurable_subtype_coe)
      ((measurable_contactPhase ε hε).comp measurable_subtype_coe) measurable_const
  · exact (BilliardRawContact.measurableSet_hasOrdinary ε hε).preimage
      (measurable_contactRawPhase ε hε)

/-- Exact live branch, including no-first-hit/free and no-first-hit/nonminimal. -/
def liveTransition (ε : ℝ) (hε : 0 < ε) (q : Raw × FlightState) : FlightState :=
  if h : hasFirstState ε hε q then afterContact ε hε ⟨q, h⟩
  else if FreeFrom (RandomBilliard.environment ε hε q.1) q.2.pose then
    ⟨q.2.clock, q.2.pose, .free⟩
  else
    ⟨q.2.clock, q.2.pose, .invalid⟩

theorem measurable_liveTransition (ε : ℝ) (hε : 0 < ε) :
    Measurable (liveTransition ε hε) := by
  unfold liveTransition
  refine Measurable.dite
    (s := {q : Raw × FlightState | hasFirstState ε hε q})
    (f := afterContact ε hε)
    (g := fun q => if FreeFrom (RandomBilliard.environment ε hε q.val.1) q.val.2.pose then
      (⟨q.val.2.clock, q.val.2.pose, .free⟩ : FlightState)
    else ⟨q.val.2.clock, q.val.2.pose, .invalid⟩) ?_ ?_ ?_
  · exact measurable_afterContact ε hε
  · exact Measurable.ite
      ((BilliardRawContact.measurableSet_freeFrom ε hε).preimage
        (measurable_stateRay.comp measurable_subtype_coe))
      (measurable_mk_state
        (measurable_clock.comp (measurable_snd.comp measurable_subtype_coe))
        (measurable_pose.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const)
      (measurable_mk_state
        (measurable_clock.comp (measurable_snd.comp measurable_subtype_coe))
        (measurable_pose.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const)
  · exact measurableSet_hasFirstState ε hε

theorem step_eq_liveTransition (ε : ℝ) (hε : 0 < ε) (q : Raw × FlightState) :
    step (RandomBilliard.environment ε hε q.1) q.2 =
      if q.2.status = .live then liveTransition ε hε q else q.2 := by
  rcases q with ⟨ω, ⟨clock, pose, status⟩⟩
  cases status <;>
    simp [step, liveTransition, hasFirstState, afterContact, contactRawPhase,
      contactPhase, contactClock, contactTime, stateRay, BilliardRawContact.firstTime,
      BilliardRawContact.hasOrdinary, BilliardRawContact.ordinaryInclination,
      BilliardRawContact.ordinarySlot] <;> rfl

/-- The genuine transition on arbitrary stored states, before any regularity
restriction. In particular, the nonminimal-contact case remains invalid. -/
theorem measurable_step (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun q : Raw × FlightState =>
      step (RandomBilliard.environment ε hε q.1) q.2) := by
  simp_rw [step_eq_liveTransition]
  exact Measurable.ite
    ((measurableSet_singleton Status.live).preimage (measurable_status.comp measurable_snd))
    (measurable_liveTransition ε hε) measurable_snd

theorem measurable_state (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Measurable (fun q : Raw × Phase =>
      state (RandomBilliard.environment ε hε q.1) q.2 n) := by
  induction n with
  | zero => exact measurable_initialState ε hε
  | succ n ih =>
      exact (measurable_step ε hε).comp (measurable_fst.prodMk ih)

theorem measurable_state_clock (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Measurable (fun q : Raw × Phase =>
      (state (RandomBilliard.environment ε hε q.1) q.2 n).clock) :=
  measurable_clock.comp (measurable_state ε hε n)

theorem measurable_state_pose (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Measurable (fun q : Raw × Phase =>
      (state (RandomBilliard.environment ε hε q.1) q.2 n).pose) :=
  measurable_pose.comp (measurable_state ε hε n)

theorem measurable_state_status (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Measurable (fun q : Raw × Phase =>
      (state (RandomBilliard.environment ε hε q.1) q.2 n).status) :=
  measurable_status.comp (measurable_state ε hε n)

#print axioms Q32.BilliardRaw.measurableSet_vacant
#print axioms Q32.BilliardRaw.measurable_initialState
#print axioms Q32.BilliardRaw.measurable_step
#print axioms Q32.BilliardRaw.measurable_state

end Q32.BilliardRaw
