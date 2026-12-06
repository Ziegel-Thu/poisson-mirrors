import MirrorDefs
import Q32LegacySegmentGeometry

/-! The actual endpoints and pairwise intersection points of a mirror family. -/

noncomputable section
open Set

namespace Q32Legacy.MirrorEnvironment

/-- Endpoints and intersections of two distinct mirror carriers. -/
def vertices (E : Q32Legacy.MirrorEnvironment) : Set Q32Legacy.Plane :=
  (⋃ i : E.Index, (E.mirror i).endpoints) ∪
    {p | ∃ i j : E.Index, i ≠ j ∧
      p ∈ (E.mirror i).carrier ∧ p ∈ (E.mirror j).carrier}

private theorem carrier_convex (s : Q32Legacy.Segment) : Convex ℝ s.carrier := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.carrier_of_angle θ hθ, Q32Legacy.carrierAt]
  exact convex_segment _ _

private theorem endpoints_finite (s : Q32Legacy.Segment) : s.endpoints.Finite := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  rw [s.endpoints_of_angle θ hθ, Q32Legacy.endpointsAt]
  exact (Set.finite_singleton _).insert _

/-- General position excludes two distinct common points: convexity would make
    the connecting segment a forbidden nondegenerate overlap. -/
theorem pair_carrier_inter_subsingleton {E : Q32Legacy.MirrorEnvironment}
    (hE : Q32Legacy.GeneralPosition E) (i j : E.Index) (hij : i ≠ j) :
    ((E.mirror i).carrier ∩ (E.mirror j).carrier).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have overlap : Q32Legacy.foundationSegment_Overlap (E.mirror i) (E.mirror j) :=
    ⟨x, y, hxy, ((carrier_convex (E.mirror i)).inter
      (carrier_convex (E.mirror j))).segment_subset hx hy⟩
  exact ((Q32Legacy.foundationSegment_generalPosition_iff_paper E).mp hE).1 i j hij overlap

/-- A finite family in general position has only finitely many actual vertices. -/
theorem vertices_finite (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) : E.vertices.Finite := by
  have hend : (⋃ i : E.Index, (E.mirror i).endpoints).Finite :=
    Set.finite_iUnion fun i => endpoints_finite (E.mirror i)
  have hpair : (⋃ i : E.Index, ⋃ j : E.Index, ⋃ (_ : i ≠ j),
      (E.mirror i).carrier ∩ (E.mirror j).carrier).Finite := by
    apply Set.finite_iUnion
    intro i
    apply Set.finite_iUnion
    intro j
    apply Set.finite_iUnion
    intro hij
    exact (pair_carrier_inter_subsingleton hE i j hij).finite
  apply hend.union
  apply hpair.subset
  intro p hp
  rcases hp with ⟨i, j, hij, hi, hj⟩
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, hi, hj⟩⟩⟩

/-- Every nonvertex mirror point lies in exactly one relative interior and in
    no other carrier.  No finiteness or general-position assumption is needed. -/
theorem nonvertex_mirror_unique_relativeInterior (E : Q32Legacy.MirrorEnvironment)
    (p : Q32Legacy.Plane) (hp : p ∈ E.mirrors) (hn : p ∉ E.vertices) :
    ∃! i : E.Index,
      p ∈ (E.mirror i).relativeInterior ∧
      ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier := by
  rcases mem_iUnion.mp hp with ⟨i, hi⟩
  have hnotend : p ∉ (E.mirror i).endpoints := by
    intro he
    apply hn
    exact Or.inl (mem_iUnion.mpr ⟨i, he⟩)
  have hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier := by
    intro j hji hj
    apply hn
    exact Or.inr ⟨j, i, hji, hj, hi⟩
  refine ⟨i, ⟨Q32Legacy.foundationSegment_mem_relativeInterior _ hi hnotend, hother⟩, ?_⟩
  intro j hj
  by_contra hji
  apply hother j hji
  rw [Q32Legacy.foundationSegment_carrier_eq]
  exact Or.inr hj.1

/-- Each vertex of a finite family in general position has a puncture-free ball. -/
theorem vertices_isolated (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (p : Q32Legacy.Plane) (hp : p ∈ E.vertices) :
    ∃ r : ℝ, 0 < r ∧ E.vertices ∩ Metric.ball p r = {p} := by
  have hf : (E.vertices \ {p}).Finite :=
    (vertices_finite E hE).subset Set.sdiff_subset
  have hopen : IsOpen (E.vertices \ {p})ᶜ := hf.isClosed.isOpen_compl
  have hpopen : p ∈ (E.vertices \ {p})ᶜ := by simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hpopen
  refine ⟨r, hr, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    have hnot : x ∉ E.vertices \ {p} := hball hxb
    have : x ∈ ({p} : Set Q32Legacy.Plane) := by
      by_contra hne
      exact hnot ⟨hx, hne⟩
    exact this
  · intro hx
    have hx' : x = p := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨hp, Metric.mem_ball_self hr⟩

#print axioms Q32Legacy.MirrorEnvironment.vertices
#print axioms Q32Legacy.MirrorEnvironment.pair_carrier_inter_subsingleton
#print axioms Q32Legacy.MirrorEnvironment.vertices_finite
#print axioms Q32Legacy.MirrorEnvironment.nonvertex_mirror_unique_relativeInterior
#print axioms Q32Legacy.MirrorEnvironment.vertices_isolated

end Q32Legacy.MirrorEnvironment
