import GeometryExterior
import Q32LegacyWholeSegments

/-!
# Finite mirror environments and their exterior component

A finite union of actual closed mirror segments is compact.  The exterior
component results for compact planar obstacles therefore apply directly, both
for any finite environment and for truncation by whole segments.  No trajectory
or intrinsic-metric construction is involved.
-/

namespace Q32Legacy.MirrorEnvironment

theorem isCompact_mirrors_of_finite (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] :
    IsCompact E.mirrors := by
  change IsCompact (⋃ i : E.Index, (E.mirror i).carrier)
  exact isCompact_iUnion (fun i => (E.mirror i).isCompact_carrier)

theorem finite_exists_unbounded_vacantComponent (E : Q32Legacy.MirrorEnvironment)
    [Finite E.Index] :
    ∃ x : Q32Legacy.Plane, x ∈ E.vacant ∧
      ¬ Bornology.IsBounded (Q32Legacy.vacantComponent E x) := by
  exact Q32Legacy.compact_compl_exists_unbounded_component (E.isCompact_mirrors_of_finite)

theorem finite_unbounded_vacantComponent_eq (E : Q32Legacy.MirrorEnvironment)
    [Finite E.Index] (x y : Q32Legacy.Plane)
    (hx : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent E x))
    (hy : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent E y)) :
    Q32Legacy.vacantComponent E x = Q32Legacy.vacantComponent E y := by
  exact Q32Legacy.compact_compl_unbounded_component_eq (E.isCompact_mirrors_of_finite) x y hx hy

theorem finite_existsUnique_unbounded_vacantComponent (E : Q32Legacy.MirrorEnvironment)
    [Finite E.Index] :
    ∃! C : Set Q32Legacy.Plane,
      (∃ x : Q32Legacy.Plane, x ∈ E.vacant ∧ C = Q32Legacy.vacantComponent E x) ∧
      ¬ Bornology.IsBounded C := by
  exact Q32Legacy.compact_compl_existsUnique_unbounded_component (E.isCompact_mirrors_of_finite)

theorem finite_vacantComponent_isOpen (E : Q32Legacy.MirrorEnvironment)
    [Finite E.Index] (x : Q32Legacy.Plane) : IsOpen (Q32Legacy.vacantComponent E x) := by
  exact Q32Legacy.compact_compl_component_isOpen (E.isCompact_mirrors_of_finite) x

theorem wholeSegmentTruncation_isCompact_mirrors (E : Q32Legacy.MirrorEnvironment) (R : ℝ) :
    IsCompact (E.wholeSegmentTruncation R).mirrors := by
  letI : Finite (E.wholeSegmentTruncation R).Index := E.wholeSegmentTruncation_finiteIndex R
  exact (E.wholeSegmentTruncation R).isCompact_mirrors_of_finite

theorem wholeSegmentTruncation_existsUnique_unbounded_vacantComponent
    (E : Q32Legacy.MirrorEnvironment) (R : ℝ) :
    ∃! C : Set Q32Legacy.Plane,
      (∃ x : Q32Legacy.Plane, x ∈ (E.wholeSegmentTruncation R).vacant ∧
        C = Q32Legacy.vacantComponent (E.wholeSegmentTruncation R) x) ∧
      ¬ Bornology.IsBounded C := by
  letI : Finite (E.wholeSegmentTruncation R).Index := E.wholeSegmentTruncation_finiteIndex R
  exact (E.wholeSegmentTruncation R).finite_existsUnique_unbounded_vacantComponent

theorem wholeSegmentTruncation_vacantComponent_isOpen
    (E : Q32Legacy.MirrorEnvironment) (R : ℝ) (x : Q32Legacy.Plane) :
    IsOpen (Q32Legacy.vacantComponent (E.wholeSegmentTruncation R) x) := by
  letI : Finite (E.wholeSegmentTruncation R).Index := E.wholeSegmentTruncation_finiteIndex R
  exact (E.wholeSegmentTruncation R).finite_vacantComponent_isOpen x

#print axioms isCompact_mirrors_of_finite
#print axioms finite_exists_unbounded_vacantComponent
#print axioms finite_unbounded_vacantComponent_eq
#print axioms finite_existsUnique_unbounded_vacantComponent
#print axioms finite_vacantComponent_isOpen
#print axioms wholeSegmentTruncation_isCompact_mirrors
#print axioms wholeSegmentTruncation_existsUnique_unbounded_vacantComponent
#print axioms wholeSegmentTruncation_vacantComponent_isOpen

end Q32Legacy.MirrorEnvironment
