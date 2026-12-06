import Q32Mathlib

/-!
# Preliminary geometry for Q3.2

Faithful to §§1,3,4 of the paper. The plane has its genuine Euclidean topology,
metric and Borel structure. Mirror inclinations are modulo π, while oriented
initial directions are modulo 2π. Closed segments descend through the quotient
by a proved periodicity, not by a chosen arbitrary representative.

Geometry adapted from the user-authorized read-only reference
`../lean/src/MirrorDefs.lean`, after reading the present paper independently.
No old task, abstract flow package, random event or escape conclusion is reused.

This file DOES NOT construct the marked Poisson probability law or a billiard
flow. `Escapes` below is only an unboundedness predicate on a supplied position
function; no theorem identifies such a function with the true reflected path.
The proposed true model and path interface is subject to top-level review.
-/

noncomputable section
open Set

namespace Q32

/-- Euclidean plane with standard complex norm, topology and Borel structure. -/
abbrev Plane := ℂ

/-- Unoriented mirror inclination, modulo π. -/
abbrev Inclination := AddCircle Real.pi

/-- Oriented initial direction, modulo 2π. -/
abbrev Direction := Real.Angle

/-- Use the inherited Borel sigma-algebra of the genuine direction circle.
`Real.Angle` is a definition, so typeclass search needs an explicit bridge. -/
instance directionMeasurableSpace : MeasurableSpace Direction :=
  inferInstanceAs (MeasurableSpace (AddCircle (2 * Real.pi)))

instance directionBorelSpace : BorelSpace Direction :=
  inferInstanceAs (BorelSpace (AddCircle (2 * Real.pi)))

/-- Physical position and oriented direction, before deleting singular states. -/
abbrev Phase := Plane × Direction

/-- Unit vector for a real angular representative (not a map on inclinations). -/
def unitDirection (θ : ℝ) : Plane :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

@[simp] theorem norm_unitDirection (θ : ℝ) : ‖unitDirection θ‖ = 1 := by
  simpa only [unitDirection, Complex.ofReal_cos, Complex.ofReal_sin] using
    Complex.norm_cos_add_sin_mul_I θ

@[simp] theorem unitDirection_add_pi (θ : ℝ) :
    unitDirection (θ + Real.pi) = -unitDirection θ := by
  simp only [unitDirection, Real.cos_add_pi, Real.sin_add_pi, Complex.ofReal_neg]
  ring

def endpointMinusAt (center : Plane) (length θ : ℝ) : Plane :=
  center - (length / 2) • unitDirection θ

def endpointPlusAt (center : Plane) (length θ : ℝ) : Plane :=
  center + (length / 2) • unitDirection θ

def carrierAt (center : Plane) (length θ : ℝ) : Set Plane :=
  segment ℝ (endpointMinusAt center length θ) (endpointPlusAt center length θ)

def endpointsAt (center : Plane) (length θ : ℝ) : Set Plane :=
  {endpointMinusAt center length θ, endpointPlusAt center length θ}

def interiorAt (center : Plane) (length θ : ℝ) : Set Plane :=
  openSegment ℝ (endpointMinusAt center length θ) (endpointPlusAt center length θ)

@[simp] theorem endpointMinusAt_add_pi (center : Plane) (length θ : ℝ) :
    endpointMinusAt center length (θ + Real.pi) = endpointPlusAt center length θ := by
  simp [endpointMinusAt, endpointPlusAt]

@[simp] theorem endpointPlusAt_add_pi (center : Plane) (length θ : ℝ) :
    endpointPlusAt center length (θ + Real.pi) = endpointMinusAt center length θ := by
  simp [endpointMinusAt, endpointPlusAt, sub_eq_add_neg]

theorem carrierAt_periodic (center : Plane) (length : ℝ) :
    Function.Periodic (carrierAt center length) Real.pi := by
  intro θ
  simp only [carrierAt, endpointMinusAt_add_pi, endpointPlusAt_add_pi]
  exact segment_symm ℝ _ _

theorem endpointsAt_periodic (center : Plane) (length : ℝ) :
    Function.Periodic (endpointsAt center length) Real.pi := by
  intro θ
  simp only [endpointsAt, endpointMinusAt_add_pi, endpointPlusAt_add_pi]
  exact Set.pair_comm _ _

theorem interiorAt_periodic (center : Plane) (length : ℝ) :
    Function.Periodic (interiorAt center length) Real.pi := by
  intro θ
  simp only [interiorAt, endpointMinusAt_add_pi, endpointPlusAt_add_pi]
  exact openSegment_symm ℝ _ _

/-- Actual nondegenerate straight mirror; no dynamical assumptions. -/
structure Segment where
  center : Plane
  inclination : Inclination
  length : ℝ
  length_pos : 0 < length

namespace Segment

def carrier (s : Segment) : Set Plane :=
  (carrierAt_periodic s.center s.length).lift s.inclination

def endpoints (s : Segment) : Set Plane :=
  (endpointsAt_periodic s.center s.length).lift s.inclination

def relativeInterior (s : Segment) : Set Plane :=
  (interiorAt_periodic s.center s.length).lift s.inclination

@[simp] theorem carrier_of_angle (s : Segment) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination) :
    s.carrier = carrierAt s.center s.length θ := by
  rw [carrier, ← hθ, Function.Periodic.lift_coe]

@[simp] theorem endpoints_of_angle (s : Segment) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination) :
    s.endpoints = endpointsAt s.center s.length θ := by
  rw [endpoints, ← hθ, Function.Periodic.lift_coe]

@[simp] theorem relativeInterior_of_angle (s : Segment) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination) :
    s.relativeInterior = interiorAt s.center s.length θ := by
  rw [relativeInterior, ← hθ, Function.Periodic.lift_coe]

theorem isCompact_carrier (s : Segment) : IsCompact s.carrier := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, carrierAt, ← convexHull_pair]
  exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ

theorem isClosed_carrier (s : Segment) : IsClosed s.carrier :=
  s.isCompact_carrier.isClosed

end Segment

/-- A geometric indexed family, locally finite by intersection with compact sets.
The bounded-length hypothesis of §4 is separate, not hidden in this structure. -/
structure MirrorEnvironment where
  Index : Type
  mirror : Index → Segment
  locallyFinite : ∀ K : Set Plane, IsCompact K →
    {i : Index | ((mirror i).carrier ∩ K).Nonempty}.Finite

namespace MirrorEnvironment

def mirrors (E : MirrorEnvironment) : Set Plane := ⋃ i : E.Index, (E.mirror i).carrier

def vacant (E : MirrorEnvironment) : Set Plane := E.mirrorsᶜ

/-- Whole-segment restriction; never cut a mirror at the truncation boundary. -/
def restrict (E : MirrorEnvironment) (S : Set E.Index) : MirrorEnvironment where
  Index := S
  mirror := fun i => E.mirror i.1
  locallyFinite := by
    intro K hK
    change ((fun i : S => i.1) ⁻¹' {i : E.Index |
      ((E.mirror i).carrier ∩ K).Nonempty}).Finite
    exact Set.Finite.preimage (f := fun i : S => i.1)
      Subtype.val_injective.injOn (E.locallyFinite K hK)

/-- Exact geometric length bound, not a dynamical hypothesis. -/
def UniformlyBoundedLengths (E : MirrorEnvironment) : Prop :=
  ∃ L : ℝ, ∀ i : E.Index, (E.mirror i).length ≤ L

end MirrorEnvironment

/-- General position from §3.1. Crossings in interiors ARE allowed. -/
structure GeneralPosition (E : MirrorEnvironment) : Prop where
  no_parallel_intersection : ∀ i j : E.Index, i ≠ j →
    (E.mirror i).inclination = (E.mirror j).inclination →
    Disjoint (E.mirror i).carrier (E.mirror j).carrier
  endpoints_avoid_others : ∀ i j : E.Index, i ≠ j →
    Disjoint (E.mirror i).endpoints (E.mirror j).carrier
  no_triple_intersection : ∀ i j k : E.Index, i ≠ j → i ≠ k → j ≠ k →
    ∀ x : Plane, ¬ (x ∈ (E.mirror i).carrier ∧
      x ∈ (E.mirror j).carrier ∧ x ∈ (E.mirror k).carrier)
  transverse_intersections_interior : ∀ i j : E.Index, i ≠ j →
    (E.mirror i).inclination ≠ (E.mirror j).inclination → ∀ x : Plane,
    x ∈ (E.mirror i).carrier → x ∈ (E.mirror j).carrier →
    x ∈ (E.mirror i).relativeInterior ∧ x ∈ (E.mirror j).relativeInterior

/-- Genuine topological connected component; empty when x is on a mirror. -/
def vacantComponent (E : MirrorEnvironment) (x : Plane) : Set Plane :=
  connectedComponentIn E.vacant x

def originComponent (E : MirrorEnvironment) : Set Plane := vacantComponent E 0

def InUnboundedComponent (E : MirrorEnvironment) (x : Plane) : Prop :=
  x ∈ E.vacant ∧ ¬ Bornology.IsBounded (vacantComponent E x)

theorem vacantComponent_subset (E : MirrorEnvironment) (x : Plane) :
    vacantComponent E x ⊆ E.vacant := connectedComponentIn_subset _ _

theorem mem_vacantComponent {E : MirrorEnvironment} {x : Plane} (hx : x ∈ E.vacant) :
    x ∈ vacantComponent E x := mem_connectedComponentIn hx

theorem vacantComponent_eq_empty {E : MirrorEnvironment} {x : Plane} (hx : x ∉ E.vacant) :
    vacantComponent E x = ∅ := connectedComponentIn_eq_empty hx

/-- Predicate on a supplied position function ONLY; not yet the true billiard event.
Escape is unbounded forward range, NOT convergence of the norm to infinity. -/
def Escapes (γ : ℝ → Plane) : Prop :=
  ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ (n : ℝ) < ‖γ t‖

def BoundedForward (γ : ℝ → Plane) : Prop :=
  ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ R

theorem escapes_iff_not_boundedForward (γ : ℝ → Plane) :
    Escapes γ ↔ ¬ BoundedForward γ := by
  constructor
  · intro h ⟨R, hR⟩
    obtain ⟨n, hn⟩ := exists_nat_gt R
    obtain ⟨t, ht, hnt⟩ := h n
    exact (not_lt_of_ge (hR t ht)) (lt_trans hn hnt)
  · intro h n
    by_contra hn
    apply h
    refine ⟨(n : ℝ), ?_⟩
    intro t ht
    by_contra ht'
    exact hn ⟨t, ht, lt_of_not_ge ht'⟩

#print axioms Q32.norm_unitDirection
#print axioms Q32.carrierAt_periodic
#print axioms Q32.Segment.carrier
#print axioms Q32.Segment.isCompact_carrier
#print axioms Q32.MirrorEnvironment.restrict
#print axioms Q32.originComponent
#print axioms Q32.escapes_iff_not_boundedForward

end Q32
