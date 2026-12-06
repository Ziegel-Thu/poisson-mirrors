import Q32Mathlib

/-!
# Closed mirror segments and forward escape

The plane is `ℂ`, with its standard Euclidean norm, metric, topology, and Borel
measurable structure.  Mirror inclinations lie in `AddCircle π`, not in the
oriented direction circle `Real.Angle`.  A segment is constructed by descending
the usual closed segment at angle θ through the π-periodic quotient; it therefore
does not depend on the choice of representative.  A mirror environment can
contain transverse intersections and has no uniform upper bound on lengths.

No reflection flow is constructed here: trajectories are just position
functions on the real time line, and escape means unbounded positive-time range.
-/

noncomputable section

open Set

namespace Q32Legacy

/-- The Euclidean plane, with the standard complex norm and Borel structure. -/
abbrev Plane := ℂ

/-- Unoriented line inclination: real angles modulo π. -/
abbrev Inclination := AddCircle Real.pi

/-- Unit vector at an *oriented real* angle; it is not itself a quotient map. -/
def unitDirection (θ : ℝ) : Plane :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

@[simp] theorem norm_unitDirection (θ : ℝ) : ‖unitDirection θ‖ = 1 := by
  simpa only [unitDirection, Complex.ofReal_cos, Complex.ofReal_sin] using
    Complex.norm_cos_add_sin_mul_I θ

@[simp] theorem unitDirection_add_pi (θ : ℝ) :
    unitDirection (θ + Real.pi) = -unitDirection θ := by
  simp only [unitDirection, Real.cos_add_pi, Real.sin_add_pi, Complex.ofReal_neg]
  ring

/-- The two representatives of the endpoints at a given real angle. -/
def endpointMinusAt (center : Plane) (length θ : ℝ) : Plane :=
  center - (length / 2) • unitDirection θ

def endpointPlusAt (center : Plane) (length θ : ℝ) : Plane :=
  center + (length / 2) • unitDirection θ

/-- The actual closed segment for a chosen real angular representative. -/
def carrierAt (center : Plane) (length θ : ℝ) : Set Plane :=
  segment ℝ (endpointMinusAt center length θ) (endpointPlusAt center length θ)

/-- The unordered endpoints for a chosen real angular representative. -/
def endpointsAt (center : Plane) (length θ : ℝ) : Set Plane :=
  {endpointMinusAt center length θ, endpointPlusAt center length θ}

/-- Relative open segment for a chosen real angular representative. -/
def interiorAt (center : Plane) (length θ : ℝ) : Set Plane :=
  openSegment ℝ (endpointMinusAt center length θ) (endpointPlusAt center length θ)

@[simp] theorem endpointMinusAt_add_pi (center : Plane) (length θ : ℝ) :
    endpointMinusAt center length (θ + Real.pi) = endpointPlusAt center length θ := by
  simp [endpointMinusAt, endpointPlusAt]

@[simp] theorem endpointPlusAt_add_pi (center : Plane) (length θ : ℝ) :
    endpointPlusAt center length (θ + Real.pi) = endpointMinusAt center length θ := by
  simp [endpointMinusAt, endpointPlusAt, sub_eq_add_neg]

/-- Swapping the endpoints proves exact π-periodicity before quotienting. -/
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

/-- A nondegenerate closed segment, specified by center, angle modulo π and length. -/
structure Segment where
  center : Plane
  inclination : Inclination
  length : ℝ
  length_pos : 0 < length

namespace Segment

/-- The carrier is the quotient lift of the actual Euclidean closed segment. -/
def carrier (s : Segment) : Set Plane :=
  (carrierAt_periodic s.center s.length).lift s.inclination

/-- The two unordered endpoints, independent of the real angle representative. -/
def endpoints (s : Segment) : Set Plane :=
  (endpointsAt_periodic s.center s.length).lift s.inclination

/-- The segment's one-dimensional relative interior. -/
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

/-- Every closed mirror is compact (and in particular closed and bounded). -/
theorem isCompact_carrier (s : Segment) : IsCompact s.carrier := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, carrierAt, ← convexHull_pair]
  exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ

theorem isClosed_carrier (s : Segment) : IsClosed s.carrier :=
  s.isCompact_carrier.isClosed

theorem isBounded_carrier (s : Segment) : Bornology.IsBounded s.carrier :=
  s.isCompact_carrier.isBounded

end Segment

/-- A family of real closed mirrors is locally finite when each compact set
meets finitely many indexed mirrors.  Lengths need not be uniformly bounded. -/
structure MirrorEnvironment where
  Index : Type
  mirror : Index → Segment
  locallyFinite : ∀ K : Set Plane, IsCompact K →
    {i : Index | ((mirror i).carrier ∩ K).Nonempty}.Finite

namespace MirrorEnvironment

/-- Union of all complete mirrors (not clipped by any truncation). -/
def mirrors (E : MirrorEnvironment) : Set Plane := ⋃ i : E.Index, (E.mirror i).carrier

/-- The plane outside every mirror. -/
def vacant (E : MirrorEnvironment) : Set Plane := E.mirrorsᶜ

/-- Restrict to any subfamily, retaining the same whole segments.  In
particular, finite truncations use exactly the same representation. -/
def restrict (E : MirrorEnvironment) (S : Set E.Index) : MirrorEnvironment where
  Index := S
  mirror := fun i => E.mirror i.1
  locallyFinite := by
    intro K hK
    change ((fun i : S => i.1) ⁻¹' {i : E.Index |
      ((E.mirror i).carrier ∩ K).Nonempty}).Finite
    exact Set.Finite.preimage (f := fun i : S => i.1)
      Subtype.val_injective.injOn (E.locallyFinite K hK)

end MirrorEnvironment

/-- Exactly the finite-subfamily general-position conditions from §3.1,
expressed on the full family.  The parallel intersection exclusion is equivalent
here to forbidding collinear overlap together with endpoint-on-other exclusions:
parallel closed segments can meet only if their supporting lines coincide, and
an isolated common point of two such segments is an endpoint of each.  Thus
transverse interior intersections and disjoint parallel mirrors are allowed. -/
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

/-- Every subfamily, including every finite truncation, inherits general position. -/
theorem GeneralPosition.restrict {E : MirrorEnvironment} (h : GeneralPosition E)
    (S : Set E.Index) : GeneralPosition (E.restrict S) where
  no_parallel_intersection := by
    intro i j hij heq
    exact h.no_parallel_intersection i.1 j.1 (fun h' => hij (Subtype.ext h')) heq
  endpoints_avoid_others := by
    intro i j hij
    exact h.endpoints_avoid_others i.1 j.1 (fun h' => hij (Subtype.ext h'))
  no_triple_intersection := by
    intro i j k hij hik hjk x
    exact h.no_triple_intersection i.1 j.1 k.1
      (fun h' => hij (Subtype.ext h')) (fun h' => hik (Subtype.ext h'))
      (fun h' => hjk (Subtype.ext h')) x
  transverse_intersections_interior := by
    intro i j hij hangle x hxi hxj
    exact h.transverse_intersections_interior i.1 j.1
      (fun h' => hij (Subtype.ext h')) hangle x hxi hxj

/-- The genuine connected component in the vacant set; empty for non-vacant x. -/
def vacantComponent (E : MirrorEnvironment) (x : Plane) : Set Plane :=
  connectedComponentIn E.vacant x

theorem vacantComponent_subset (E : MirrorEnvironment) (x : Plane) :
    vacantComponent E x ⊆ E.vacant := connectedComponentIn_subset _ _

theorem mem_vacantComponent {E : MirrorEnvironment} {x : Plane} (hx : x ∈ E.vacant) :
    x ∈ vacantComponent E x := mem_connectedComponentIn hx

theorem vacantComponent_connected {E : MirrorEnvironment} {x : Plane} (hx : x ∈ E.vacant) :
    IsConnected (vacantComponent E x) := isConnected_connectedComponentIn_iff.mpr hx

theorem vacantComponent_eq_empty {E : MirrorEnvironment} {x : Plane} (hx : x ∉ E.vacant) :
    vacantComponent E x = ∅ := connectedComponentIn_eq_empty hx

/-- Escape means unbounded forward position, not convergence to infinity. -/
def Escapes (γ : ℝ → Plane) : Prop :=
  ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ (n : ℝ) < ‖γ t‖

/-- The positions in the entire nonnegative-time orbit have a common norm bound. -/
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

theorem boundedForward_iff_not_escapes (γ : ℝ → Plane) :
    BoundedForward γ ↔ ¬ Escapes γ := by
  rw [escapes_iff_not_boundedForward]
  exact not_not.symm

#print axioms Q32Legacy.norm_unitDirection
#print axioms Q32Legacy.carrierAt_periodic
#print axioms Q32Legacy.Segment.carrier_of_angle
#print axioms Q32Legacy.GeneralPosition.restrict
#print axioms Q32Legacy.Segment.isCompact_carrier
#print axioms Q32Legacy.Segment.isClosed_carrier
#print axioms Q32Legacy.Segment.isBounded_carrier
#print axioms Q32Legacy.escapes_iff_not_boundedForward
#print axioms Q32Legacy.boundedForward_iff_not_escapes

end Q32Legacy
