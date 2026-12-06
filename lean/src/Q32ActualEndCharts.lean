import Q32ActualSeamCharts
import GeometryMirrorDoubleEnds

noncomputable section
open Set Topology
namespace Q32.FlatSurface

def Q32SheetwiseChart.restrictTarget {X : Type*} [MetricSpace X] {D : Bool → Set X}
    {coord : Bool → X → Plane} (A : Q32SheetwiseChart D coord) (T : Set Plane) (hT : IsOpen T) :
    Q32SheetwiseChart D coord where
  chart := (A.chart.symm.restrOpen T hT).symm
  localIso := by
    intro x hx
    change x ∈ A.chart.source ∩ A.chart ⁻¹' T at hx
    obtain ⟨V,hV,hxV,hsub,hI⟩ := A.localIso x hx.1
    let S := A.chart.source ∩ A.chart ⁻¹' T
    refine ⟨V ∩ S,hV.inter (A.chart.isOpen_inter_preimage hT),⟨hxV,hx⟩,
      inter_subset_right,?_⟩
    intro a b
    exact hI ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩
  sheetMotion := A.sheetMotion
  sheetFormula := by
    intro b x hx
    exact A.sheetFormula b x ⟨hx.1.1,hx.2⟩
end Q32.FlatSurface

namespace Q32Legacy
open Q32.FlatSurface

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

def q32_actualEndChart (R : ℝ) (b : Bool) :
    Q32SheetwiseChart (q32_sheetRegion E q) (q32_sheetCoord E q) :=
  (q32_actualSheetChart E q b).restrictTarget (mirrorExterior R) (isOpen_lt continuous_const continuous_norm)

theorem q32_actualEndChart_source (R : ℝ) (b : Bool) :
    (q32_actualEndChart E q R b).chart.source =
      q32_sheetRegion E q b ∩ (fun x : Q32DoubleRegular E q => mirrorDoubleFold E q x.val) ⁻¹'
        mirrorExterior R := by
  ext x
  change (x ∈ (q32_actualSheetBaseChart E q b).source ∧
      q32_actualSheetBaseChart E q b x ∈ mirrorExterior R) ↔ _
  rw [q32_actualSheetBaseChart_source]
  constructor <;> rintro ⟨hx,h⟩ <;> refine ⟨hx,?_⟩
  · rw [q32_actualSheetBaseChart_apply E q b x hx] at h
    cases b <;> simpa [q32_sheetCoord,mirrorExterior,norm_star] using h
  · rw [q32_actualSheetBaseChart_apply E q b x hx]
    cases b <;> simpa [q32_sheetCoord,mirrorExterior,norm_star] using h

theorem q32_actualEndChart_target (R : ℝ) (b : Bool)
    (hU : mirrorExterior R ⊆ vacantComponent E q) :
    (q32_actualEndChart E q R b).chart.target = mirrorExterior R := by
  change (q32_actualSheetBaseChart E q b).target ∩ mirrorExterior R = _
  apply inter_eq_right.mpr
  intro z hz
  let p : Plane := if b then z else star z
  have hp : p ∈ mirrorExterior R := by
    cases b <;> simpa [p,mirrorExterior,norm_star] using hz
  let w := q32_sheetLift E q b ⟨p,hU hp⟩
  have hw := q32_sheetLift_mem E q b ⟨p,hU hp⟩
  have hwt : (q32_actualSheetBaseChart E q b) w ∈ (q32_actualSheetBaseChart E q b).target :=
    (q32_actualSheetBaseChart E q b).map_source (q32_actualSheetBaseChart_source E q b ▸ hw)
  rw [q32_actualSheetBaseChart_apply E q b w hw] at hwt
  have he : q32_sheetCoord E q b w = z := by
    change (if b then mirrorDoubleFold E q w.val else star (mirrorDoubleFold E q w.val)) = z
    rw [show mirrorDoubleFold E q w.val = p from q32_sheetLift_fold E q b _]
    cases b <;> simp [p]
  rwa [he] at hwt

theorem q32_actualEndChart_cover (R : ℝ)
    (hU : mirrorExterior R ⊆ vacantComponent E q) :
    (⋃ b, (q32_actualEndChart E q R b).chart.source) =
      {x : Q32DoubleRegular E q |
         x.val ∉ mirrorDoubleFold E q ⁻¹' Metric.closedBall (0:Plane) R} := by
  ext x
  have he : mirrorDoubleFold E q x.val ∈ mirrorExterior R ↔
      x.val ∉ mirrorDoubleFold E q ⁻¹' Metric.closedBall (0:Plane) R := by
    simp [mirrorExterior,Metric.mem_closedBall,dist_zero_right]
  constructor
  · intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    rw [q32_actualEndChart_source] at hb
    exact he.mp hb.2
  · intro h
    have hu := he.mpr h
    have hcover : x.val ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    obtain ⟨b,y,hy⟩ : ∃ (b : Bool) (y : IntrinsicCompletion (vacantComponent E q)), q32_sheetCopy E q b y = x.val := by
      rcases hcover with ⟨y,hy⟩ | ⟨y,hy⟩
      · exact ⟨true,y,hy⟩
      · exact ⟨false,y,hy⟩
    have hpy : intrinsicCompletionPosition (vacantComponent E q) y ∈ vacantComponent E q := by
      rw [← q32_sheetCopy_fold E q b,hy]
      exact hU hu
    have hyr : y ∈ range (intrinsicCompletionInclusion (vacantComponent E q)) := by
      rwa [intrinsicCompletion_range_eq_preimage]
    obtain ⟨v,hv⟩ := hyr
    refine mem_iUnion.mpr ⟨b,?_⟩
    rw [q32_actualEndChart_source]
    exact ⟨⟨v,by change q32_sheetCopy E q b (intrinsicCompletionInclusion _ v) = _; rw [hv,hy]⟩,hu⟩

#print axioms q32_actualEndChart_target
#print axioms q32_actualEndChart_cover
end Q32Legacy
