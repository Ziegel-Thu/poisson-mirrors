import BilliardMeasurable
import ConfigurationEventIncidence

/-!
# Closed-window contacts of the actual Raw mirror family

Compact real time and segment parameters are projected before pulling back
the Borel representatives of the two angle circles. Raw contacts are a
countable union over the actual active slots, with repetitions retained.
-/

noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped Classical

namespace Q32.BilliardRawContact
open Billiard PoissonModel

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : MeasurableSub₂ Direction :=
  inferInstanceAs (MeasurableSub₂ (AddCircle (2 * Real.pi)))

def orientedRep (α : Direction) : ℝ :=
  (AddCircle.measurableEquivIco (2 * Real.pi) 0 α : ℝ)

@[simp] theorem coe_orientedRep (α : Direction) : (orientedRep α : Direction) = α :=
  AddCircle.coe_equivIco

theorem measurable_orientedRep : Measurable orientedRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

theorem velocity_eq_unitDirection (α : Direction) :
    velocity α = unitDirection (orientedRep α) := by
  calc
    velocity α = velocity ((orientedRep α : ℝ) : Direction) := by rw [coe_orientedRep]
    _ = unitDirection (orientedRep α) := by
      simp only [velocity, Real.Angle.coe_toCircle, Real.Angle.cos_coe,
        Real.Angle.sin_coe, unitDirection]

theorem measurable_velocity : Measurable velocity := by
  rw [show velocity = (fun α => unitDirection (orientedRep α)) from
    funext velocity_eq_unitDirection]
  exact SegmentIncidence.measurable_unitDirection.comp measurable_orientedRep

theorem measurable_ray : Measurable (fun q : Phase × ℝ => ray q.1 q.2) :=
  measurable_fst.fst.add
    (measurable_snd.smul (measurable_velocity.comp measurable_fst.snd))

theorem measurable_directionInclination : Measurable directionInclination := by
  have hc : Continuous directionInclination := by
    apply continuous_coinduced_dom.mpr
    exact AddCircle.continuous_mk' Real.pi
  exact hc.measurable

theorem measurable_doubleInclination : Measurable doubleInclination := by
  have hc : Continuous doubleInclination := by
    apply continuous_coinduced_dom.mpr
    exact (AddCircle.continuous_mk' (2 * Real.pi)).comp
      (continuous_const.mul continuous_id)
  exact hc.measurable

theorem measurable_reflect : Measurable (fun q : Inclination × Direction => reflect q.1 q.2) :=
  (measurable_doubleInclination.comp measurable_fst).sub measurable_snd

private abbrev RealParams := (Plane × ℝ) × (Plane × ℝ)

private theorem closed_real_window (ε a b : ℝ) :
    IsClosed {p : RealParams | ∃ t ∈ Icc a b,
      ∃ s ∈ Icc (-ε / 2) (ε / 2),
        p.2.1 + s • unitDirection p.2.2 = p.1.1 + t • unitDirection p.1.2} := by
  let T := {t : ℝ // t ∈ Icc a b}
  let U := {s : ℝ // s ∈ Icc (-ε / 2) (ε / 2)}
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (RealParams × (T × U)) := {q |
    q.1.2.1 + (q.2.2 : ℝ) • unitDirection q.1.2.2 =
      q.1.1.1 + (q.2.1 : ℝ) • unitDirection q.1.1.2}
  have hS : IsClosed S := by
    apply isClosed_eq
    · exact continuous_fst.snd.fst.add
        ((continuous_subtype_val.comp continuous_snd.snd).smul
          (SegmentIncidence.continuous_unitDirection.comp continuous_fst.snd.snd))
    · exact continuous_fst.fst.fst.add
        ((continuous_subtype_val.comp continuous_snd.fst).smul
          (SegmentIncidence.continuous_unitDirection.comp continuous_fst.fst.snd))
  have hp := isClosedMap_fst_of_compactSpace S hS
  convert hp using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right,
    S, T, U, Subtype.exists]
  tauto

theorem measurableSet_segmentWindow (ε : ℝ) (hε : 0 < ε) (a b : ℝ) :
    MeasurableSet {p : Phase × Marked | ∃ t ∈ Icc a b,
      ray p.1 t ∈ (SegmentIncidence.segmentAt ε hε p.2).carrier} := by
  let f : Phase × Marked → RealParams := fun p =>
    ((p.1.1, orientedRep p.1.2), (p.2.1, SegmentIncidence.angleRep p.2.2))
  have hf : Measurable f :=
    (measurable_fst.fst.prodMk (measurable_orientedRep.comp measurable_fst.snd)).prodMk
      (measurable_snd.fst.prodMk (SegmentIncidence.measurable_angleRep.comp measurable_snd.snd))
  have heq : {p : Phase × Marked | ∃ t ∈ Icc a b,
        ray p.1 t ∈ (SegmentIncidence.segmentAt ε hε p.2).carrier} =
      f ⁻¹' {p : RealParams | ∃ t ∈ Icc a b,
        ∃ s ∈ Icc (-ε / 2) (ε / 2),
          p.2.1 + s • unitDirection p.2.2 = p.1.1 + t • unitDirection p.1.2} := by
    ext p
    simp only [mem_setOf_eq, mem_preimage, f]
    constructor
    · rintro ⟨t, ht, hi⟩
      obtain ⟨s, hs, he⟩ := (SegmentIncidence.incident_iff_parameter ε hε p.2 _).mp hi
      exact ⟨t, ht, s, hs, by simpa [ray, velocity_eq_unitDirection] using he⟩
    · rintro ⟨t, ht, s, hs, he⟩
      exact ⟨t, ht, (SegmentIncidence.incident_iff_parameter ε hε p.2 _).mpr
        ⟨s, hs, by simpa [ray, velocity_eq_unitDirection] using he⟩⟩
  rw [heq]
  exact (closed_real_window ε a b).measurableSet.preimage hf

def windowHit (ε : ℝ) (hε : 0 < ε) (a b : ℝ) (q : Raw × Phase) : Prop :=
  ∃ t ∈ Icc a b, ray q.2 t ∈ (RandomBilliard.environment ε hε q.1).mirrors

theorem windowHit_iff_slots (ε : ℝ) (hε : 0 < ε) (a b : ℝ) (q : Raw × Phase) :
    windowHit ε hε a b q ↔ ∃ s : Slot, active q.1 s ∧
      ∃ t ∈ Icc a b, ray q.2 t ∈
        (SegmentIncidence.segmentAt ε hε (point q.1 s, mark q.1 s)).carrier := by
  constructor
  · rintro ⟨t, ht, hi⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hi
    exact ⟨s.val, s.property, t, ht, hs⟩
  · rintro ⟨s, hs, t, ht, hi⟩
    exact ⟨t, ht, mem_iUnion.mpr ⟨⟨s, hs⟩, hi⟩⟩

theorem measurableSet_windowHit (ε : ℝ) (hε : 0 < ε) (a b : ℝ) :
    MeasurableSet {q : Raw × Phase | windowHit ε hε a b q} := by
  have heq : {q : Raw × Phase | windowHit ε hε a b q} =
      ⋃ s : Slot, {q : Raw × Phase | active q.1 s ∧ ∃ t ∈ Icc a b,
        ray q.2 t ∈ (SegmentIncidence.segmentAt ε hε (point q.1 s, mark q.1 s)).carrier} := by
    ext q
    simp only [mem_iUnion, mem_setOf_eq]
    exact windowHit_iff_slots ε hε a b q
  rw [heq]
  apply MeasurableSet.iUnion
  intro s
  have hf : Measurable (fun q : Raw × Phase =>
      (q.2, (point q.1 s, mark q.1 s))) :=
    measurable_snd.prodMk
      (((measurable_point s).comp measurable_fst).prodMk
        ((measurable_mark s).comp measurable_fst))
  have hh := (measurableSet_segmentWindow ε hε a b).preimage hf
  exact ((measurableSet_active s).preimage measurable_fst).inter hh

#print axioms Q32.BilliardRawContact.measurableSet_windowHit

end Q32.BilliardRawContact
