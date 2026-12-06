import Q32ConeMetricLocalization

noncomputable section
open Classical Set Topology MeasureTheory
open scoped Topology
namespace Q32Legacy
open Q32.FlatSurface

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

abbrev Q32DoubleRegular := RegularPart (MirrorDouble E q) (q32_actualDoubleSingular E q)

def q32_actualFirstSheetReg (p : vacantComponent E q) : Q32DoubleRegular E q :=
  ⟨q32_doubleFirstSheet E q p,q32_doubleFirstSheet_regular E q p⟩

theorem q32_actualFirstSheetReg_continuous : Continuous (q32_actualFirstSheetReg E q) :=
  (q32_doubleFirstSheet_isOpenEmbedding E q).continuous.subtype_mk _

theorem q32_actualFirstSheetReg_range :
    range (q32_actualFirstSheetReg E q) =
      Subtype.val ⁻¹' range (q32_doubleFirstSheet E q) := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,Subtype.ext hp⟩

def q32_actualFirstSheetInv (p : Plane) : Q32DoubleRegular E q :=
  if hp : p ∈ vacantComponent E q then q32_actualFirstSheetReg E q ⟨p,hp⟩
  else q32_actualFirstSheetReg E q (Classical.choice
    (Fact.out : IsConnected (vacantComponent E q)).nonempty.to_subtype)

theorem q32_actualFirstSheetInv_on (p : Plane) (hp : p ∈ vacantComponent E q) :
    q32_actualFirstSheetInv E q p = q32_actualFirstSheetReg E q ⟨p,hp⟩ :=
  dif_pos hp

/-- The actual first sheet carries a single global position chart; it
is locally isometric, not asserted to be globally Euclidean. -/
def q32_actualFirstSheetChart : OpenPartialHomeomorph (Q32DoubleRegular E q) Plane where
  toFun := fun z => mirrorDoubleFold E q z.val
  invFun := q32_actualFirstSheetInv E q
  source := range (q32_actualFirstSheetReg E q)
  target := vacantComponent E q
  map_source' := by
    rintro _ ⟨p,rfl⟩
    change mirrorDoubleFold E q (q32_doubleFirstSheet E q p) ∈ vacantComponent E q
    rw [q32_doubleFirstSheet_fold]
    exact p.property
  map_target' := by
    intro p hp
    rw [q32_actualFirstSheetInv_on E q p hp]
    exact mem_range_self _
  left_inv' := by
    rintro _ ⟨p,rfl⟩
    change q32_actualFirstSheetInv E q (mirrorDoubleFold E q (q32_doubleFirstSheet E q p)) =
      q32_actualFirstSheetReg E q p
    rw [q32_doubleFirstSheet_fold,q32_actualFirstSheetInv_on E q _ p.property]
  right_inv' := by
    intro p hp
    change mirrorDoubleFold E q ((q32_actualFirstSheetInv E q p).val) = p
    rw [q32_actualFirstSheetInv_on E q p hp]
    exact q32_doubleFirstSheet_fold E q ⟨p,hp⟩
  continuousOn_toFun := ((mirrorDoubleFold_lipschitz E q).continuous.comp
    continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (q32_actualFirstSheetReg_continuous E q).congr (fun p => (q32_actualFirstSheetInv_on E q p.val p.property).symm)
  open_source := by
    rw [q32_actualFirstSheetReg_range]
    exact (q32_doubleFirstSheet_isOpenEmbedding E q).isOpen_range.preimage continuous_subtype_val
  open_target := Fact.out

#print axioms q32_actualFirstSheetChart
end Q32Legacy
