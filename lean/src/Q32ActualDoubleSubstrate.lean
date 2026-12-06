import GeometryDoubleFlatSide
import GeometryFiniteFibers
import Q32FiniteEmptyGeometry
import Q32MirrorEnvironmentAdapter

noncomputable section
open Set Topology
open scoped Topology
namespace Q32Legacy

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index]
  [Fact (GeneralPosition E)] (q : Plane)
  [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

theorem q32_vertices_subset_mirrors : E.vertices ⊆ E.mirrors := by
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective (E.mirror i).inclination
    rw [(E.mirror i).endpoints_of_angle θ hθ] at hi
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [(E.mirror i).carrier_of_angle θ hθ,carrierAt]
    change p ∈ {_,_} at hi
    rcases hi with rfl | hp
    · exact left_mem_segment ℝ _ _
    · have h : p = _ := hp
      subst p
      exact right_mem_segment ℝ _ _
  · obtain ⟨i,j,hij,hi,hj⟩ := hp
    exact mem_iUnion.mpr ⟨i,hi⟩

theorem q32_doubleFold_vertex_preimage_finite :
    (mirrorDoubleFold E q ⁻¹' E.vertices).Finite := by
  have hsingle (p : Plane) : (intrinsicCompletionPosition (vacantComponent E q) ⁻¹' {p}).Finite :=
    E.completionFiber_finite Fact.out q p
  have hVertices := E.vertices_finite Fact.out
  letI : Finite E.vertices := hVertices.to_subtype
  have heq : intrinsicCompletionPosition (vacantComponent E q) ⁻¹' E.vertices =
      ⋃ p : E.vertices, intrinsicCompletionPosition (vacantComponent E q) ⁻¹' {p.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨_,hx⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      change intrinsicCompletionPosition (vacantComponent E q) x ∈ E.vertices
      rw [show intrinsicCompletionPosition (vacantComponent E q) x = p.val from hp]
      exact p.property
  have hbase : (intrinsicCompletionPosition (vacantComponent E q) ⁻¹' E.vertices).Finite := by
    rw [heq]
    exact Set.finite_iUnion (fun p => hsingle p.val)
  rw [mirrorDouble_fold_preimage E q]
  exact (hbase.image _).union (hbase.image _)

def q32_actualDoubleSingular : Finset (MirrorDouble E q) :=
  (q32_doubleFold_vertex_preimage_finite E q).toFinset

@[simp] theorem q32_actualDoubleSingular_mem (ξ : MirrorDouble E q) :
    ξ ∈ q32_actualDoubleSingular E q ↔ mirrorDoubleFold E q ξ ∈ E.vertices := by
  simp [q32_actualDoubleSingular]

def q32_doubleFirstSheet (p : vacantComponent E q) : MirrorDouble E q :=
  mirrorDoubleLeft E q (intrinsicCompletionInclusion (vacantComponent E q)
    ((intrinsicDomainHomeomorph (vacantComponent E q)).symm p))

@[simp] theorem q32_doubleFirstSheet_fold (p : vacantComponent E q) :
    mirrorDoubleFold E q (q32_doubleFirstSheet E q p) = p.val := by
  rw [q32_doubleFirstSheet,mirrorDoubleFold_left,intrinsicCompletionPosition_inclusion]
  rfl

theorem q32_doubleFirstSheet_range :
    range (q32_doubleFirstSheet E q) = (range (mirrorDoubleRight E q))ᶜ := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩ ⟨y,hy⟩
    have hxy := (mirrorDoubleLeft_eq_right_iff E q
      (intrinsicCompletionInclusion (vacantComponent E q)
        ((intrinsicDomainHomeomorph (vacantComponent E q)).symm p)) y).mp hy.symm
    exact hxy.2 ⟨_,rfl⟩
  · intro hz
    have hc : z ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    rcases hc with ⟨x,rfl⟩ | hr
    · have hx : x ∈ range (intrinsicCompletionInclusion (vacantComponent E q)) := by
        by_contra hb
        exact hz ⟨x,(mirrorDouble_glue_boundary E q ⟨x,hb⟩).symm⟩
      obtain ⟨w,rfl⟩ := hx
      refine ⟨intrinsicDomainHomeomorph (vacantComponent E q) w,?_⟩
      simp [q32_doubleFirstSheet]
    · exact (hz hr).elim

theorem q32_doubleFirstSheet_isOpenEmbedding :
    IsOpenEmbedding (q32_doubleFirstSheet E q) := by
  have he : IsEmbedding (q32_doubleFirstSheet E q) :=
    (mirrorDoubleLeft_isometry E q).isEmbedding.comp
      ((intrinsicCompletionInclusion_isometry (vacantComponent E q)).isEmbedding.comp
        (intrinsicDomainHomeomorph (vacantComponent E q)).symm.isEmbedding)
  exact ⟨he,by
    rw [q32_doubleFirstSheet_range]
    exact (mirrorDoubleRight_isometry E q).isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem q32_doubleFirstSheet_regular (p : vacantComponent E q) :
    q32_doubleFirstSheet E q p ∉ q32_actualDoubleSingular E q := by
  intro hp
  have hv := (q32_actualDoubleSingular_mem E q _).mp hp
  rw [q32_doubleFirstSheet_fold] at hv
  exact (vacantComponent_subset E q p.property) (q32_vertices_subset_mirrors E hv)

#print axioms q32_doubleFold_vertex_preimage_finite
#print axioms q32_doubleFirstSheet_isOpenEmbedding
#print axioms q32_doubleFirstSheet_regular
end Q32Legacy
