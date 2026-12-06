import Q32MirrorTwoLeafFrontier
import Q32OpenSubspaceChart

noncomputable section
open Set Topology
open scoped NNReal
namespace Q32Legacy
open Q32.FlatSurface

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

def q32_sheetCopy (b : Bool) : IntrinsicCompletion (vacantComponent E q) → MirrorDouble E q :=
  if b then mirrorDoubleLeft E q else mirrorDoubleRight E q

theorem q32_sheetCopy_isometry (b : Bool) : Isometry (q32_sheetCopy E q b) := by
  cases b
  · exact mirrorDoubleRight_isometry E q
  · exact mirrorDoubleLeft_isometry E q

theorem q32_sheetCopy_fold (b : Bool) (x : IntrinsicCompletion (vacantComponent E q)) :
    mirrorDoubleFold E q (q32_sheetCopy E q b x) = intrinsicCompletionPosition (vacantComponent E q) x := by
  cases b
  · exact mirrorDoubleFold_right E q x
  · exact mirrorDoubleFold_left E q x

def q32_sheetInterior (b : Bool) : Set (MirrorDouble E q) :=
  range (q32_sheetCopy E q b ∘ intrinsicCompletionInclusion (vacantComponent E q))

def q32_sheetRegion (b : Bool) : Set (Q32DoubleRegular E q) :=
  Subtype.val ⁻¹' q32_sheetInterior E q b

def q32_sheetCoord (b : Bool) (z : Q32DoubleRegular E q) : Plane :=
  if b then mirrorDoubleFold E q z.val else star (mirrorDoubleFold E q z.val)

theorem q32_sheetInterior_eq (b : Bool) :
    q32_sheetInterior E q b = (range (q32_sheetCopy E q (!b)))ᶜ := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩ ⟨y,hy⟩
    have hb : intrinsicCompletionInclusion (vacantComponent E q) x ∈
        intrinsicCompletionBoundary (vacantComponent E q) := by
      cases b
      · exact ((mirrorDoubleLeft_eq_right_iff E q y _).mp hy).1 ▸
          ((mirrorDoubleLeft_eq_right_iff E q y _).mp hy).2
      · exact ((mirrorDoubleLeft_eq_right_iff E q _ y).mp hy.symm).2
    exact hb ⟨x,rfl⟩
  · intro hz
    have hcover : z ∈ range (q32_sheetCopy E q b) ∪ range (q32_sheetCopy E q (!b)) := by
      cases b
      · change z ∈ range (mirrorDoubleRight E q) ∪ range (mirrorDoubleLeft E q)
        rw [union_comm,mirrorDouble_cover E q]; trivial
      · change z ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q)
        rw [mirrorDouble_cover E q]; trivial
    rcases hcover with ⟨x,rfl⟩ | hc
    · by_contra hb
      have hb' : x ∈ intrinsicCompletionBoundary (vacantComponent E q) :=
        fun hh => by
          obtain ⟨y,rfl⟩ := hh
          exact hb ⟨y,rfl⟩
      apply hz
      refine ⟨x,?_⟩
      cases b
      · exact mirrorDouble_glue_boundary E q ⟨x,hb'⟩
      · exact (mirrorDouble_glue_boundary E q ⟨x,hb'⟩).symm
    · exact (hz hc).elim

theorem q32_sheetRegion_open (b : Bool) : IsOpen (q32_sheetRegion E q b) := by
  rw [q32_sheetRegion,q32_sheetInterior_eq]
  exact (((q32_sheetCopy_isometry E q (!b)).isClosedEmbedding.isClosed_range).isOpen_compl).preimage
    continuous_subtype_val

theorem q32_sheetRegion_disjoint (b : Bool) :
    Disjoint (q32_sheetRegion E q b) (q32_sheetRegion E q (!b)) := by
  rw [q32_sheetRegion,q32_sheetInterior_eq]
  apply Set.disjoint_left.mpr
  intro z hz
  rintro ⟨w,hw⟩
  exact hz ⟨_,hw⟩

theorem q32_sheetRegion_dense : Dense (⋃ b, q32_sheetRegion E q b) := by
  apply dense_iff_inter_open.mpr
  intro V hV hne
  obtain ⟨z,hz⟩ := hne
  have hsing : IsOpen {p : MirrorDouble E q | p ∉ q32_actualDoubleSingular E q} :=
    (q32_actualDoubleSingular E q).finite_toSet.isClosed.isOpen_compl
  have hval : IsOpen (Subtype.val '' V : Set (MirrorDouble E q)) :=
    hsing.isOpenMap_subtype_val V hV
  have hz' : z.val ∈ (Subtype.val '' V : Set (MirrorDouble E q)) := ⟨z,hz,rfl⟩
  have hcover : ∃ b x, q32_sheetCopy E q b x = z.val := by
    have hh : z.val ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    rcases hh with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨true,x,hx⟩
    · exact ⟨false,x,hx⟩
  obtain ⟨b,x,hx⟩ := hcover
  have hOpen := hval.preimage (q32_sheetCopy_isometry E q b).continuous
  have hn : ((q32_sheetCopy E q b) ⁻¹' (Subtype.val '' V)).Nonempty :=
    ⟨x,by change q32_sheetCopy E q b x ∈ (Subtype.val '' V : Set (MirrorDouble E q)); rwa [hx]⟩
  obtain ⟨u,hu⟩ := (intrinsicCompletionInclusion_denseRange (vacantComponent E q)).exists_mem_open hOpen hn
  obtain ⟨y,hy,he⟩ := hu
  exact ⟨y,hy,mem_iUnion.mpr ⟨b,⟨u,he.symm⟩⟩⟩

theorem q32_sheetCoord_local (b : Bool) (z : Q32DoubleRegular E q)
    (hz : z ∈ q32_sheetRegion E q b) :
    ∃ V : Set (Q32DoubleRegular E q), IsOpen V ∧ z ∈ V ∧ V ⊆ q32_sheetRegion E q b ∧
      Isometry (fun y : V => q32_sheetCoord E q b y.val) := by
  let U := vacantComponent E q
  obtain ⟨x,hx⟩ := hz
  simp only [Function.comp_apply] at hx
  obtain ⟨r,hr,hball,heq⟩ := intrinsicEDist_locally_eq_edist (Fact.out : IsOpen U) x.point
  let K : Set (Q32DoubleRegular E q) := (fun a => mirrorDoubleFold E q a.val) ⁻¹'
    Metric.ball (x.point : ℂ) r
  let V := q32_sheetRegion E q b ∩ K
  have hfold (y : IntrinsicDomain U) :
      mirrorDoubleFold E q ((q32_sheetCopy E q b) (intrinsicCompletionInclusion U y)) = y.point.val := by
    rw [q32_sheetCopy_fold,intrinsicCompletionPosition_inclusion]
    rfl
  refine ⟨V,(q32_sheetRegion_open E q b).inter (Metric.isOpen_ball.preimage
    ((mirrorDoubleFold_lipschitz E q).continuous.comp continuous_subtype_val)),
    ⟨⟨x,hx⟩,?_⟩,inter_subset_left,?_⟩
  · change mirrorDoubleFold E q z.val ∈ Metric.ball (x.point : ℂ) r
    rw [← hx,hfold]
    exact Metric.mem_ball_self hr
  · intro y w
    obtain ⟨y',hy⟩ := y.property.1
    obtain ⟨w',hw⟩ := w.property.1
    simp only [Function.comp_apply] at hy hw
    have hy' : (y'.point : ℂ) ∈ Metric.ball (x.point : ℂ) r := by
      have hh := y.property.2
      change mirrorDoubleFold E q y.val.val ∈ Metric.ball (x.point : ℂ) r at hh
      rwa [← hy,hfold] at hh
    have hw' : (w'.point : ℂ) ∈ Metric.ball (x.point : ℂ) r := by
      have hh := w.property.2
      change mirrorDoubleFold E q w.val.val ∈ Metric.ball (x.point : ℂ) r at hh
      rwa [← hw,hfold] at hh
    change edist (q32_sheetCoord E q b y.val) (q32_sheetCoord E q b w.val) = edist y.val.val w.val.val
    rw [← hy,← hw,(q32_sheetCopy_isometry E q b).edist_eq,
      (intrinsicCompletionInclusion_isometry U).edist_eq,intrinsicDomain_edist_eq,heq _ _ hy' hw']
    unfold q32_sheetCoord
    rw [← hy,← hw,hfold,hfold]
    cases b
    · change edist (Complex.conjLIE y'.point.val) (Complex.conjLIE w'.point.val) = _
      exact Complex.conjLIE.isometry.edist_eq _ _
    · rfl

#print axioms q32_sheetRegion_dense
#print axioms q32_sheetCoord_local
end Q32Legacy
