import BilliardMeasurable

/-!
# Finite truncation by complete mirror segments

Retain exactly those entire segments that meet a closed ball.  Local finiteness
and compactness of the ball make the retained index type finite, even when the
radius is negative and without any uniform bound on segment lengths.  This file
proves only the set-theoretic and connected-component consequences; it does not
construct or compare reflected trajectories.
-/


namespace Q32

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

theorem truncation_connectedComponentIn_subset {α : Type*}
    [TopologicalSpace α] {F M : Set α} (hFM : F ⊆ M) (x : α) :
    connectedComponentIn Mᶜ x ⊆ connectedComponentIn Fᶜ x :=
  connectedComponentIn_mono x (Set.compl_subset_compl.mpr hFM)

theorem unbounded_of_subset {α : Type*} [PseudoMetricSpace α]
    {s t : Set α} (hst : s ⊆ t) (hs : ¬ Bornology.IsBounded s) :
    ¬ Bornology.IsBounded t := fun ht => hs (ht.subset hst)

end Q32

namespace Q32.MirrorEnvironment

/-- The indices of mirrors meeting the closed ball, with no clipping of carriers. -/
def wholeSegmentIndices (E : Q32.MirrorEnvironment) (R : ℝ) : Set E.Index :=
  {i | ((E.mirror i).carrier ∩ Metric.closedBall (0 : Q32.Plane) R).Nonempty}

/-- Restrict the family to those indices while retaining each complete segment. -/
def wholeSegmentTruncation (E : Q32.MirrorEnvironment) (R : ℝ) :
    Q32.MirrorEnvironment := E.restrict (E.wholeSegmentIndices R)

theorem wholeSegmentIndices_finite (E : Q32.MirrorEnvironment) (R : ℝ) :
    (E.wholeSegmentIndices R).Finite :=
  E.locallyFinite (Metric.closedBall (0 : Q32.Plane) R) (isCompact_closedBall _ _)

theorem wholeSegmentTruncation_finiteIndex (E : Q32.MirrorEnvironment) (R : ℝ) :
    Finite (E.wholeSegmentTruncation R).Index :=
  (E.wholeSegmentIndices_finite R).to_subtype

theorem wholeSegmentTruncation_mirror (E : Q32.MirrorEnvironment) (R : ℝ)
    (i : (E.wholeSegmentTruncation R).Index) :
    (E.wholeSegmentTruncation R).mirror i = E.mirror i.1 := rfl

theorem wholeSegmentTruncation_mirrors_subset (E : Q32.MirrorEnvironment) (R : ℝ) :
    (E.wholeSegmentTruncation R).mirrors ⊆ E.mirrors := by
  intro x hx
  change x ∈ ⋃ i : (E.wholeSegmentTruncation R).Index,
    ((E.wholeSegmentTruncation R).mirror i).carrier at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  change x ∈ ⋃ i : E.Index, (E.mirror i).carrier
  exact Set.mem_iUnion.mpr ⟨i.1, hi⟩

theorem wholeSegmentTruncation_mirrors_inter_closedBall (E : Q32.MirrorEnvironment)
    (R : ℝ) :
    (E.wholeSegmentTruncation R).mirrors ∩ Metric.closedBall (0 : Q32.Plane) R =
      E.mirrors ∩ Metric.closedBall (0 : Q32.Plane) R := by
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

theorem wholeSegmentTruncation_generalPosition {E : Q32.MirrorEnvironment}
    (hE : Q32.GeneralPosition E) (R : ℝ) :
    Q32.GeneralPosition (E.wholeSegmentTruncation R) :=
  hE.restrict (E.wholeSegmentIndices R)

theorem vacantComponent_subset_wholeSegmentTruncation (E : Q32.MirrorEnvironment)
    (R : ℝ) (x : Q32.Plane) :
    Q32.vacantComponent E x ⊆ Q32.vacantComponent (E.wholeSegmentTruncation R) x :=
  Q32.truncation_connectedComponentIn_subset (E.wholeSegmentTruncation_mirrors_subset R) x

theorem wholeSegmentTruncation_unbounded (E : Q32.MirrorEnvironment)
    (R : ℝ) (x : Q32.Plane)
    (hU : ¬ Bornology.IsBounded (Q32.vacantComponent E x)) :
    ¬ Bornology.IsBounded (Q32.vacantComponent (E.wholeSegmentTruncation R) x) :=
  Q32.unbounded_of_subset (E.vacantComponent_subset_wholeSegmentTruncation R x) hU

end Q32.MirrorEnvironment

#print axioms Q32.MirrorEnvironment.wholeSegmentIndices
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation
#print axioms Q32.MirrorEnvironment.wholeSegmentIndices_finite
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation_finiteIndex
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation_mirror
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation_mirrors_subset
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation_mirrors_inter_closedBall
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation_generalPosition
#print axioms Q32.MirrorEnvironment.vacantComponent_subset_wholeSegmentTruncation
#print axioms Q32.MirrorEnvironment.wholeSegmentTruncation_unbounded


namespace Q32.MirrorEnvironment

/-- An initial point in an unbounded vacant component stays in one after
whole-segment deletion; the start remains genuinely vacant. -/
theorem inUnbounded_wholeSegmentTruncation (E : Q32.MirrorEnvironment)
    (R : ℝ) (x : Q32.Plane) (hx : Q32.InUnboundedComponent E x) :
    Q32.InUnboundedComponent (E.wholeSegmentTruncation R) x := by
  refine ⟨?_, E.wholeSegmentTruncation_unbounded R x hx.2⟩
  exact fun h => hx.1 (E.wholeSegmentTruncation_mirrors_subset R h)

end Q32.MirrorEnvironment
