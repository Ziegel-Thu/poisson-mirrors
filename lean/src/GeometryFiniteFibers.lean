import GeometryMirrorSideFiber
import GeometryCrossingFiber
import GeometryEndpointFiber
import GeometryCompletionInterior
import GeometryMirrorVertices
import GeometryFiniteVacancy
import FoundationMirrorTopology

/-! Finite position fibers of the actual intrinsic completion of a vacant component. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Q32Legacy

/-- Two limits witnessed by processes in the same actual side are equal. -/
private theorem side_completion_limit_unique (U S : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (p : ℂ)
    (ξ η : IntrinsicCompletion U)
    (hξ : IsSideCompletionLimit U S p ξ) (hη : IsSideCompletionLimit U S p η) :
    ξ = η := by
  obtain ⟨_, _, _, _, hξunique⟩ := hξ
  obtain ⟨y, hy, hyp, hyη, _⟩ := hη
  exact tendsto_nhds_unique (hξunique y hy hyp) hyη

/-- An actual cover of a set by finitely many labels, each identifying at most
one point, gives both finiteness and the numerical cardinality bound. -/
private theorem finite_of_unique_labels {α β : Type*} [Finite β] (s : Set α)
    (P : β → α → Prop)
    (hcover : ∀ x ∈ s, ∃ b, P b x)
    (hunique : ∀ b x y, P b x → P b y → x = y) :
    s.Finite ∧ s.ncard ≤ Nat.card β := by
  classical
  let f : s → β := fun x => Classical.choose (hcover x x.property)
  have hf (x : s) : P (f x) x := Classical.choose_spec (hcover x x.property)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact hunique (f x) x y (hf x) (hxy ▸ hf y)
  haveI : Finite s := Finite.of_injective f hinj
  refine ⟨Set.finite_coe_iff.mp inferInstance, ?_⟩
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hinj

namespace MirrorEnvironment

/-- The actual single-position inverse image of the completion-position map. -/
def completionFiber (E : Q32Legacy.MirrorEnvironment) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] (p : Q32Legacy.Plane) :
    Set (Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q)) :=
  {ξ | Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ = p}

theorem completionFiber_inside (E : Q32Legacy.MirrorEnvironment) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] (p : Q32Legacy.vacantComponent E q) :
    E.completionFiber q (p : Q32Legacy.Plane) =
      {Q32Legacy.intrinsicCompletionInclusion (Q32Legacy.vacantComponent E q) (Q32Legacy.IntrinsicDomain.mk p)} := by
  ext ξ
  constructor
  · intro hξ
    exact Set.mem_singleton_iff.mpr
      (intrinsicCompletion_position_fiber_unique (vacantComponent E q) p ξ hξ)
  · intro hξ
    obtain rfl := Set.mem_singleton_iff.mp hξ
    exact intrinsicCompletionPosition_inclusion _ _

/-- A point in the ambient closure of a component that is off the mirrors
lies in the component: a small vacant ball meets the component and is connected. -/
private theorem mem_component_of_mem_closure_off_mirrors (E : Q32Legacy.MirrorEnvironment)
    (q p : Q32Legacy.Plane) (hp : p ∉ E.mirrors)
    (hclose : p ∈ closure (Q32Legacy.vacantComponent E q)) :
    p ∈ Q32Legacy.vacantComponent E q := by
  have hpvac : p ∈ E.vacant := hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (foundationMirrorTopology_isOpen_vacant E) p hpvac
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hclose r hr
  have hzball : z ∈ Metric.ball p r := by simpa [Metric.mem_ball, dist_comm] using hdist
  have hsub : Metric.ball p r ⊆ connectedComponentIn E.vacant z :=
    (convex_ball p r).isPreconnected.subset_connectedComponentIn hzball hball
  have heq : connectedComponentIn E.vacant q = connectedComponentIn E.vacant z :=
    connectedComponentIn_eq hz
  change p ∈ connectedComponentIn E.vacant q
  rw [heq]
  exact hsub (Metric.mem_ball_self hr)

/-- The ambient position of a completion point belongs to the closure of the
original component, without asserting that every closure point has a lift. -/
private theorem position_mem_component_closure (E : Q32Legacy.MirrorEnvironment) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q)) :
    Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ ∈
      closure (Q32Legacy.vacantComponent E q) := by
  apply map_mem_closure (intrinsicCompletionPosition_continuous _) 
    (intrinsicCompletionInclusion_denseRange _ ξ)
  rintro _ ⟨x, rfl⟩
  simpa only [intrinsicCompletionPosition_inclusion, intrinsicDomainPosition] using x.point.property

theorem completionFiber_empty_of_off_mirrors (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (q p : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (hpm : p ∉ E.mirrors) (hpU : p ∉ Q32Legacy.vacantComponent E q) :
    E.completionFiber q p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro ξ hξ
  apply hpU
  apply mem_component_of_mem_closure_off_mirrors E q p hpm
  have hpos : intrinsicCompletionPosition (vacantComponent E q) ξ = p := hξ
  rw [← hpos]
  exact position_mem_component_closure E q ξ

theorem completionBoundary_position_mem_mirrors (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (ξ : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent E q))
    (hξ : ξ ∉ Set.range (Q32Legacy.intrinsicCompletionInclusion (Q32Legacy.vacantComponent E q))) :
    Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ξ ∈ E.mirrors := by
  by_contra hpm
  have hpU : intrinsicCompletionPosition (vacantComponent E q) ξ ∉ vacantComponent E q := by
    intro hp
    apply hξ
    rw [intrinsicCompletion_range_eq_preimage]
    exact hp
  have hempty := E.completionFiber_empty_of_off_mirrors q
    (intrinsicCompletionPosition (vacantComponent E q) ξ) hpm hpU
  have hm : ξ ∈ E.completionFiber q (intrinsicCompletionPosition (vacantComponent E q) ξ) := rfl
  rw [hempty] at hm
  exact hm

theorem completionFiber_nonvertex (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q p : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (hpm : p ∈ E.mirrors) (hpv : p ∉ E.vertices) :
    (E.completionFiber q p).Finite ∧ (E.completionFiber q p).ncard ≤ 2 := by
  obtain ⟨i, hi, r, hr, g, hg, hline, hlocal, hfiber, hsep⟩ :=
    E.exists_nonvertex_side_fiber q p hpm hpv
  let P : Bool → IntrinsicCompletion (vacantComponent E q) → Prop :=
    fun b ξ => IsSideCompletionLimit (vacantComponent E q) (mirrorHalfSide g r b) p ξ
  have hbound := finite_of_unique_labels (E.completionFiber q p) P
    (by
      intro ξ hξ
      obtain ⟨b, _, _, hb⟩ := (hfiber ξ).mp hξ
      exact ⟨b, hb⟩)
    (by
      intro b ξ η hξ hη
      exact side_completion_limit_unique _ _ p ξ η hξ hη)
  simpa using hbound

theorem completionFiber_endpoint (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (i : E.Index) (p : Q32Legacy.Plane) (hp : p ∈ (E.mirror i).endpoints) :
    (E.completionFiber q p).Finite ∧ (E.completionFiber q p).ncard ≤ 1 := by
  obtain ⟨R, hR, g, hg, hlocal, hmeet, hexists⟩ := E.exists_endpoint_fiber hE i p hp q
  have hsub : (E.completionFiber q p).Subsingleton := by
    intro ξ hξ η hη
    obtain ⟨ζ, _, _, huniq⟩ := hexists (hmeet ξ hξ)
    exact (huniq ξ hξ).trans (huniq η hη).symm
  have hf : (E.completionFiber q p).Finite := hsub.finite
  letI : Finite (E.completionFiber q p) := hf
  exact ⟨hf, Set.ncard_le_one_iff_subsingleton.mpr hsub⟩

theorem completionFiber_crossing (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (i j : E.Index) (hij : i ≠ j) (p : Q32Legacy.Plane)
    (hpi : p ∈ (E.mirror i).carrier) (hpj : p ∈ (E.mirror j).carrier) :
    (E.completionFiber q p).Finite ∧ (E.completionFiber q p).ncard ≤ 4 := by
  obtain ⟨r, hr, g, h, hg, hh, hgl, hhl, hne, hlocal, hfiber, hsep⟩ :=
    E.exists_crossing_fiber hE i j hij p hpi hpj q
  let P : (Bool × Bool) → IntrinsicCompletion (vacantComponent E q) → Prop :=
    fun b ξ => IsSideCompletionLimit (vacantComponent E q)
      (crossingSector g h p r b.1 b.2) p ξ
  have hbound := finite_of_unique_labels (E.completionFiber q p) P
    (by
      intro ξ hξ
      obtain ⟨a, b, _, _, hab⟩ := (hfiber ξ).mp hξ
      exact ⟨(a, b), hab⟩)
    (by
      intro b ξ η hξ hη
      exact side_completion_limit_unique _ _ p ξ η hξ hη)
  simpa using hbound

theorem completionFiber_finite (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q p : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    (E.completionFiber q p).Finite := by
  by_cases hpU : p ∈ vacantComponent E q
  · rw [E.completionFiber_inside q ⟨p, hpU⟩]
    exact Set.finite_singleton _
  by_cases hpm : p ∈ E.mirrors
  · by_cases hpv : p ∈ E.vertices
    · rcases hpv with hend | hcross
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hend
        exact (E.completionFiber_endpoint hE q i p hi).1
      · obtain ⟨i, j, hij, hi, hj⟩ := hcross
        exact (E.completionFiber_crossing hE q i j hij p hi hj).1
    · exact (E.completionFiber_nonvertex hE q p hpm hpv).1
  · rw [E.completionFiber_empty_of_off_mirrors q p hpm hpU]
    exact Set.finite_empty

theorem completionFiber_ncard_le_four (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q p : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))] :
    (E.completionFiber q p).ncard ≤ 4 := by
  by_cases hpU : p ∈ vacantComponent E q
  · rw [E.completionFiber_inside q ⟨p, hpU⟩]
    simp
  by_cases hpm : p ∈ E.mirrors
  · by_cases hpv : p ∈ E.vertices
    · rcases hpv with hend | hcross
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hend
        exact le_trans (E.completionFiber_endpoint hE q i p hi).2 (by decide)
      · obtain ⟨i, j, hij, hi, hj⟩ := hcross
        exact (E.completionFiber_crossing hE q i j hij p hi hj).2
    · exact le_trans (E.completionFiber_nonvertex hE q p hpm hpv).2 (by decide)
  · rw [E.completionFiber_empty_of_off_mirrors q p hpm hpU]
    simp

end MirrorEnvironment

#print axioms Q32Legacy.side_completion_limit_unique
#print axioms Q32Legacy.finite_of_unique_labels
#print axioms Q32Legacy.MirrorEnvironment.mem_component_of_mem_closure_off_mirrors
#print axioms Q32Legacy.MirrorEnvironment.position_mem_component_closure
#print axioms Q32Legacy.MirrorEnvironment.completionFiber
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_inside
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_empty_of_off_mirrors
#print axioms Q32Legacy.MirrorEnvironment.completionBoundary_position_mem_mirrors
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_nonvertex
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_endpoint
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_crossing
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_finite
#print axioms Q32Legacy.MirrorEnvironment.completionFiber_ncard_le_four

end Q32Legacy
