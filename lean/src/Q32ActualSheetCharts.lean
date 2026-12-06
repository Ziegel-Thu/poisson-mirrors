import Q32ActualSheetRegions

noncomputable section
open Classical Set Topology
namespace Q32Legacy
open Q32.FlatSurface

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

def q32_sheetLift (b : Bool) (p : vacantComponent E q) : Q32DoubleRegular E q := by
  let x := (intrinsicDomainHomeomorph (vacantComponent E q)).symm p
  refine ⟨q32_sheetCopy E q b (intrinsicCompletionInclusion _ x),?_⟩
  intro h
  have hv := (q32_actualDoubleSingular_mem E q _).mp h
  rw [q32_sheetCopy_fold,intrinsicCompletionPosition_inclusion] at hv
  exact (vacantComponent_subset E q p.property) (q32_vertices_subset_mirrors E hv)

theorem q32_sheetLift_fold (b : Bool) (p : vacantComponent E q) :
    mirrorDoubleFold E q (q32_sheetLift E q b p).val = p.val := by
  unfold q32_sheetLift
  rw [q32_sheetCopy_fold,intrinsicCompletionPosition_inclusion]
  rfl

theorem q32_sheetLift_continuous (b : Bool) : Continuous (q32_sheetLift E q b) :=
  ((q32_sheetCopy_isometry E q b).continuous.comp
    ((intrinsicCompletionInclusion_isometry (vacantComponent E q)).continuous.comp
      (intrinsicDomainHomeomorph (vacantComponent E q)).symm.continuous)).subtype_mk _

theorem q32_sheetLift_mem (b : Bool) (p : vacantComponent E q) :
    q32_sheetLift E q b p ∈ q32_sheetRegion E q b :=
  ⟨(intrinsicDomainHomeomorph (vacantComponent E q)).symm p,rfl⟩

theorem q32_sheetRegion_eq_range (b : Bool) :
    q32_sheetRegion E q b = range (q32_sheetLift E q b) := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨(intrinsicDomainHomeomorph (vacantComponent E q)) x,?_⟩
    apply Subtype.ext
    change q32_sheetCopy E q b (intrinsicCompletionInclusion _
      ((intrinsicDomainHomeomorph (vacantComponent E q)).symm
        ((intrinsicDomainHomeomorph (vacantComponent E q)) x))) = _
    rw [Homeomorph.symm_apply_apply]
    exact hx
  · rintro ⟨p,rfl⟩
    exact q32_sheetLift_mem E q b p

theorem q32_sheetInteriorChart_sources :
    (q32_actualFirstSheetChart E q).source = q32_sheetRegion E q true := by
  rw [q32_sheetRegion_eq_range]
  rfl

theorem q32_sheetRegion_fold_mem (b : Bool) (z : q32_sheetRegion E q b) :
    mirrorDoubleFold E q z.val.val ∈ vacantComponent E q := by
  have hz : z.val ∈ range (q32_sheetLift E q b) :=
    (Set.ext_iff.mp (q32_sheetRegion_eq_range E q b) z.val).mp z.property
  obtain ⟨p,hp⟩ := hz
  rw [← hp,q32_sheetLift_fold]
  exact p.property

def q32_sheetInteriorHomeo (b : Bool) : q32_sheetRegion E q b ≃ₜ vacantComponent E q where
  toFun := fun z => ⟨mirrorDoubleFold E q z.val.val,q32_sheetRegion_fold_mem E q b z⟩
  invFun := fun p => ⟨q32_sheetLift E q b p,q32_sheetLift_mem E q b p⟩
  left_inv := by
    intro z
    have hz : z.val ∈ range (q32_sheetLift E q b) :=
      (Set.ext_iff.mp (q32_sheetRegion_eq_range E q b) z.val).mp z.property
    obtain ⟨p,hp⟩ := hz
    have he : z = ⟨q32_sheetLift E q b p,q32_sheetLift_mem E q b p⟩ := Subtype.ext hp.symm
    subst z
    apply Subtype.ext
    exact congrArg (q32_sheetLift E q b) (Subtype.ext (q32_sheetLift_fold E q b p))
  right_inv := fun p => Subtype.ext (q32_sheetLift_fold E q b p)
  continuous_toFun := ((((mirrorDoubleFold_lipschitz E q).continuous.comp
    continuous_subtype_val).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (q32_sheetLift_continuous E q b).subtype_mk _

theorem q32_sheetInteriorHomeo_apply (b : Bool) (z : q32_sheetRegion E q b) :
    (q32_sheetInteriorHomeo E q b z).val = mirrorDoubleFold E q z.val.val := rfl

def q32_actualSecondSheetChart : OpenPartialHomeomorph (Q32DoubleRegular E q) Plane :=
  (q32_openSubspaceChart _ _ (q32_sheetRegion_open E q false) Fact.out
    (q32_sheetInteriorHomeo E q false)
    ⟨q32_sheetLift E q false (Classical.choice (Fact.out : IsConnected (vacantComponent E q)).nonempty.to_subtype),
      q32_sheetLift_mem E q false _⟩).transHomeomorph Complex.conjLIE.toHomeomorph

theorem q32_actualSecondSheetChart_source :
    (q32_actualSecondSheetChart E q).source = q32_sheetRegion E q false := by
  simp only [q32_actualSecondSheetChart,OpenPartialHomeomorph.transHomeomorph_source]
  rfl

theorem q32_actualSecondSheetChart_apply (x : Q32DoubleRegular E q) (hx : x ∈ q32_sheetRegion E q false) :
    q32_actualSecondSheetChart E q x = q32_sheetCoord E q false x := by
  unfold q32_actualSecondSheetChart
  rw [OpenPartialHomeomorph.transHomeomorph_apply,Function.comp_apply,q32_openSubspaceChart_apply hx,q32_sheetInteriorHomeo_apply]
  rfl

def q32_actualSheetBaseChart (b : Bool) : OpenPartialHomeomorph (Q32DoubleRegular E q) Plane :=
  if b then q32_actualFirstSheetChart E q else q32_actualSecondSheetChart E q

theorem q32_actualSheetBaseChart_source (b : Bool) :
    (q32_actualSheetBaseChart E q b).source = q32_sheetRegion E q b := by
  cases b
  · exact q32_actualSecondSheetChart_source E q
  · exact q32_sheetInteriorChart_sources E q

theorem q32_actualSheetBaseChart_apply (b : Bool) (x : Q32DoubleRegular E q)
    (hx : x ∈ q32_sheetRegion E q b) :
    q32_actualSheetBaseChart E q b x = q32_sheetCoord E q b x := by
  cases b
  · exact q32_actualSecondSheetChart_apply E q x hx
  · rfl

def q32_actualSheetChart (b : Bool) :
    Q32SheetwiseChart (q32_sheetRegion E q) (q32_sheetCoord E q) where
  chart := q32_actualSheetBaseChart E q b
  localIso := by
    intro x hx
    rw [q32_actualSheetBaseChart_source] at hx ⊢
    obtain ⟨V,hV,hxV,hsub,hI⟩ := q32_sheetCoord_local E q b x hx
    refine ⟨V,hV,hxV,hsub,?_⟩
    intro a c
    simpa only [q32_actualSheetBaseChart_apply E q b _ (hsub a.property),
      q32_actualSheetBaseChart_apply E q b _ (hsub c.property)] using hI a c
  sheetMotion := fun _ => Q32.FlatSurface.OrientedRigidMotion.one
  sheetFormula := by
    intro j x hx
    have hx' : x ∈ q32_sheetRegion E q b := q32_actualSheetBaseChart_source E q b ▸ hx.1
    have h : j = b := by
      cases j <;> cases b
      · rfl
      · exact ((Set.disjoint_left.mp (q32_sheetRegion_disjoint E q true)) hx' hx.2).elim
      · exact ((Set.disjoint_left.mp (q32_sheetRegion_disjoint E q false)) hx' hx.2).elim
      · rfl
    subst j
    rw [q32_actualSheetBaseChart_apply E q b x hx',Q32.FlatSurface.OrientedRigidMotion.one_apply]

#print axioms q32_actualSheetChart
end Q32Legacy
