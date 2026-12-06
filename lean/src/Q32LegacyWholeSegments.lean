import MirrorDefs
import GeometryTruncation

/-!
# Finite truncation by complete mirror segments

Retain exactly those entire segments that meet a closed ball.  Local finiteness
and compactness of the ball make the retained index type finite, even when the
radius is negative and without any uniform bound on segment lengths.  This file
proves only the set-theoretic and connected-component consequences; it does not
construct or compare reflected trajectories.
-/

namespace Q32Legacy.MirrorEnvironment

/-- The indices of mirrors meeting the closed ball, with no clipping of carriers. -/
def wholeSegmentIndices (E : Q32Legacy.MirrorEnvironment) (R : ℝ) : Set E.Index :=
  {i | ((E.mirror i).carrier ∩ Metric.closedBall (0 : Q32Legacy.Plane) R).Nonempty}

/-- Restrict the family to those indices while retaining each complete segment. -/
def wholeSegmentTruncation (E : Q32Legacy.MirrorEnvironment) (R : ℝ) :
    Q32Legacy.MirrorEnvironment := E.restrict (E.wholeSegmentIndices R)

theorem wholeSegmentIndices_finite (E : Q32Legacy.MirrorEnvironment) (R : ℝ) :
    (E.wholeSegmentIndices R).Finite :=
  E.locallyFinite (Metric.closedBall (0 : Q32Legacy.Plane) R) (isCompact_closedBall _ _)

theorem wholeSegmentTruncation_finiteIndex (E : Q32Legacy.MirrorEnvironment) (R : ℝ) :
    Finite (E.wholeSegmentTruncation R).Index :=
  (E.wholeSegmentIndices_finite R).to_subtype

theorem wholeSegmentTruncation_mirror (E : Q32Legacy.MirrorEnvironment) (R : ℝ)
    (i : (E.wholeSegmentTruncation R).Index) :
    (E.wholeSegmentTruncation R).mirror i = E.mirror i.1 := rfl

theorem wholeSegmentTruncation_mirrors_subset (E : Q32Legacy.MirrorEnvironment) (R : ℝ) :
    (E.wholeSegmentTruncation R).mirrors ⊆ E.mirrors := by
  intro x hx
  change x ∈ ⋃ i : (E.wholeSegmentTruncation R).Index,
    ((E.wholeSegmentTruncation R).mirror i).carrier at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  change x ∈ ⋃ i : E.Index, (E.mirror i).carrier
  exact Set.mem_iUnion.mpr ⟨i.1, hi⟩

theorem wholeSegmentTruncation_mirrors_inter_closedBall (E : Q32Legacy.MirrorEnvironment)
    (R : ℝ) :
    (E.wholeSegmentTruncation R).mirrors ∩ Metric.closedBall (0 : Q32Legacy.Plane) R =
      E.mirrors ∩ Metric.closedBall (0 : Q32Legacy.Plane) R := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨E.wholeSegmentTruncation_mirrors_subset R hx.1, hx.2⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i : E.Index, x ∈ (E.mirror i).carrier :=
      Set.mem_iUnion.mp hx.1
    have hi' : i ∈ E.wholeSegmentIndices R := ⟨x, hi, hx.2⟩
    refine ⟨?_, hx.2⟩
    change x ∈ ⋃ j : (E.wholeSegmentTruncation R).Index,
      ((E.wholeSegmentTruncation R).mirror j).carrier
    exact Set.mem_iUnion.mpr ⟨⟨i, hi'⟩, hi⟩

theorem wholeSegmentTruncation_generalPosition {E : Q32Legacy.MirrorEnvironment}
    (hE : Q32Legacy.GeneralPosition E) (R : ℝ) :
    Q32Legacy.GeneralPosition (E.wholeSegmentTruncation R) :=
  hE.restrict (E.wholeSegmentIndices R)

theorem vacantComponent_subset_wholeSegmentTruncation (E : Q32Legacy.MirrorEnvironment)
    (R : ℝ) (x : Q32Legacy.Plane) :
    Q32Legacy.vacantComponent E x ⊆ Q32Legacy.vacantComponent (E.wholeSegmentTruncation R) x :=
  Q32Legacy.truncation_connectedComponentIn_subset (E.wholeSegmentTruncation_mirrors_subset R) x

theorem wholeSegmentTruncation_unbounded (E : Q32Legacy.MirrorEnvironment)
    (R : ℝ) (x : Q32Legacy.Plane)
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent E x)) :
    ¬ Bornology.IsBounded (Q32Legacy.vacantComponent (E.wholeSegmentTruncation R) x) :=
  Q32Legacy.unbounded_of_subset (E.vacantComponent_subset_wholeSegmentTruncation R x) hU

end Q32Legacy.MirrorEnvironment

#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentIndices
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentIndices_finite
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation_finiteIndex
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation_mirror
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation_mirrors_subset
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation_mirrors_inter_closedBall
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation_generalPosition
#print axioms Q32Legacy.MirrorEnvironment.vacantComponent_subset_wholeSegmentTruncation
#print axioms Q32Legacy.MirrorEnvironment.wholeSegmentTruncation_unbounded
