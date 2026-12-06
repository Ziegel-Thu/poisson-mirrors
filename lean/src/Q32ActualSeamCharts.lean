import Q32ActualSheetCharts
import GeometryDoubleFlatSide

noncomputable section
open Classical Set Topology
namespace Q32Legacy
open Q32.FlatSurface

def q32_liftRigid (g : OrientedRigidMotion) : Q32.FlatSurface.OrientedRigidMotion :=
  ⟨g.angle,g.translation⟩

def q32_conjugateRigid (g : OrientedRigidMotion) : Q32.FlatSurface.OrientedRigidMotion :=
  ⟨-g.angle,star g.translation⟩

theorem q32_conjugateRigid_apply (g : OrientedRigidMotion) (z : Plane) :
    (q32_conjugateRigid g).apply (star z) = star (g.apply z) := by
  change (((-g.angle).toCircle : ℂ) * star z + star g.translation) =
    star ((g.angle.toCircle : ℂ) * z + g.translation)
  simp only [Real.Angle.toCircle_neg,Circle.coe_inv_eq_conj,star_add,star_mul]
  change star (g.angle.toCircle : ℂ) * star z + star g.translation =
    star z * star (g.angle.toCircle : ℂ) + star g.translation
  rw [mul_comm (star (g.angle.toCircle : ℂ)) (star z)]

private def q32_shrinkIsometricBall {X : Type*} [MetricSpace X] {p : X} {r s : ℝ}
    {hr : 0 < r} (h : s ≤ r) (e : Metric.ball p r ≃ᵢ Metric.ball (0:Plane) r)
    (h0 : (e ⟨p,Metric.mem_ball_self hr⟩).val = 0) :
    Metric.ball p s ≃ᵢ Metric.ball (0:Plane) s := by
  let a (x : Metric.ball p s) : Metric.ball p r := ⟨x.val,x.property.trans_le h⟩
  let b (x : Metric.ball (0:Plane) s) : Metric.ball (0:Plane) r := ⟨x.val,x.property.trans_le h⟩
  have he (x : Metric.ball p r) : dist (e x).val 0 = dist x.val p := by
    simpa only [Subtype.dist_eq,h0] using e.isometry.dist_eq x ⟨p,Metric.mem_ball_self hr⟩
  let f (x : Metric.ball p s) : Metric.ball (0:Plane) s := ⟨(e (a x)).val,by
    change dist (e (a x)).val 0 < s
    rw [he]
    exact x.property⟩
  let inv (x : Metric.ball (0:Plane) s) : Metric.ball p s := ⟨(e.symm (b x)).val,by
    change dist (e.symm (b x)).val p < s
    rw [← he,e.apply_symm_apply]
    exact x.property⟩
  refine ⟨⟨f,inv,?_,?_⟩,?_⟩
  · intro x
    apply Subtype.ext
    change (e.symm (e (a x))).val = x.val
    rw [e.symm_apply_apply]
  · intro x
    apply Subtype.ext
    change (e (e.symm (b x))).val = x.val
    rw [e.apply_symm_apply]
  · intro x y
    exact e.isometry (a x) (a y)

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

def q32_seamHalfFold (b : Bool) (w : Plane) : Plane :=
  if (if b then 0 ≤ w.im else w.im ≤ 0) then w else star w

theorem q32_seamHalfFold_left (b : Bool) (w : Plane)
    (h : if b then 0 ≤ w.im else w.im ≤ 0) : q32_seamHalfFold b w = w :=
  if_pos h

theorem q32_seamHalfFold_right (b : Bool) (w : Plane)
    (h : if b then 0 ≤ w.im else w.im ≤ 0) : q32_seamHalfFold b (star w) = w := by
  by_cases h0 : w.im = 0
  · have he : star w = w := by apply Complex.ext <;> simp [h0]
    rw [he]
    exact q32_seamHalfFold_left b w h
  · have hn : ¬ (if b then 0 ≤ (star w).im else (star w).im ≤ 0) := by
      intro h'
      apply h0
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Complex.star_def,Complex.conj_im] at h h' <;> linarith
    rw [q32_seamHalfFold,if_neg hn,star_star]

structure Q32SeamFoldChart (z : Q32DoubleRegular E q) where
  data : Q32SheetwiseChart (q32_sheetRegion E q) (q32_sheetCoord E q)
  center : z ∈ data.chart.source
  center_zero : data.chart z = 0
  motion : OrientedRigidMotion
  side : Bool
  mirror : E.Index
  contact_interior : mirrorDoubleFold E q z.val ∈ (E.mirror mirror).relativeInterior
  line : motion.apply '' {x : ℂ | x.im = 0} = (E.mirror mirror).supportingLine
  position : ∀ x ∈ data.chart.source,
    mirrorDoubleFold E q x.val = motion.apply (q32_seamHalfFold side (data.chart x))
  contact : ∀ x ∈ data.chart.source, mirrorDoubleFold E q x.val ∈ E.mirrors ↔ (data.chart x).im = 0

theorem q32_actualSeamChart_withFold (z : Q32DoubleRegular E q)
    (hzL : z ∉ q32_sheetRegion E q true) (hzR : z ∉ q32_sheetRegion E q false) :
    Nonempty (Q32SeamFoldChart E q z) := by
  let U := vacantComponent E q
  have hz' : z.val ∈ range (mirrorDoubleLeft E q) := by
    by_contra h
    apply hzR
    change z.val ∈ q32_sheetInterior E q false
    rw [q32_sheetInterior_eq]
    exact h
  obtain ⟨ξ,hz⟩ := hz'
  let p := intrinsicCompletionPosition U ξ
  have hp : p ∈ E.mirrors := by
    apply E.completionBoundary_position_mem_mirrors q ξ
    rintro ⟨y,hy⟩
    exact hzL ⟨y,by change mirrorDoubleLeft E q (intrinsicCompletionInclusion U y) = _; rw [hy,hz]⟩
  have hv : p ∉ E.vertices := by
    intro h
    apply z.property
    exact (q32_actualDoubleSingular_mem E q _).mpr (by rw [← hz,mirrorDoubleFold_left]; exact h)
  obtain ⟨r,hr,g,_,e,h0,hL,hR,b₀,i,hi,hline,hside⟩ :=
    mirrorDouble_nonvertex_flat_ball_with_side E q p hp hv ξ rfl
  have hopen : IsOpen {x : MirrorDouble E q | x ∉ q32_actualDoubleSingular E q} :=
    (q32_actualDoubleSingular E q).finite_toSet.isClosed.isOpen_compl
  obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp hopen z.val z.property
  let s := min r t
  have hs : 0 < s := lt_min hr ht
  have hss : s ≤ r := min_le_left _ _
  have hreg : Metric.ball (mirrorDoubleLeft E q ξ) s ⊆
      {x : MirrorDouble E q | x ∉ q32_actualDoubleSingular E q} := by
    rw [hz]
    exact (Metric.ball_subset_ball (min_le_right _ _)).trans hsub
  let a : Metric.ball z s ≃ᵢ Metric.ball (mirrorDoubleLeft E q ξ) s := by
    let f (x : Metric.ball z s) : Metric.ball (mirrorDoubleLeft E q ξ) s :=
      ⟨x.val.val,by rw [hz]; exact x.property⟩
    let inv (x : Metric.ball (mirrorDoubleLeft E q ξ) s) : Metric.ball z s :=
      ⟨⟨x.val,hreg x.property⟩,by
        change dist x.val z.val < s
        rw [← hz]
        exact x.property⟩
    exact ⟨⟨f,inv,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  let f := a.trans (q32_shrinkIsometricBall (hr := hr) hss e h0)
  let c := q32_openSubspaceChart (Metric.ball z s) (Metric.ball (0:Plane) s)
    Metric.isOpen_ball Metric.isOpen_ball f.toHomeomorph ⟨z,Metric.mem_ball_self hs⟩
  have hc (x : Q32DoubleRegular E q) (hx : x ∈ Metric.ball z s) :
      c x = (e ⟨x.val, (a ⟨x,hx⟩).property.trans_le hss⟩).val :=
    q32_openSubspaceChart_apply hx
  let m (b : Bool) : Q32.FlatSurface.OrientedRigidMotion :=
    if b then q32_liftRigid g.symm else q32_conjugateRigid g.symm
  refine let A : Q32SheetwiseChart (q32_sheetRegion E q) (q32_sheetCoord E q) := ⟨c,?_,m,?_⟩; ?_
  · intro x hx
    refine ⟨Metric.ball z s,Metric.isOpen_ball,hx,Subset.rfl,?_⟩
    intro y w
    have hh (v : Metric.ball z s) : c v.val = (f v).val := q32_openSubspaceChart_apply v.property
    change edist (c y.val) (c w.val) = edist y w
    rw [hh y,hh w]
    exact f.isometry y w
  · intro b x hx
    have hxc : x ∈ Metric.ball z s := hx.1
    obtain ⟨y,hy⟩ := hx.2
    have he : q32_sheetCopy E q b (intrinsicCompletionInclusion U y) = x.val := hy
    rw [hc x hxc]
    cases b
    · have he' : mirrorDoubleRight E q (intrinsicCompletionInclusion U y) = x.val := he
      have hmatch :
          (e ⟨x.val,(a ⟨x,hxc⟩).property.trans_le hss⟩).val =
            star (g.symm.apply (mirrorDoubleFold E q x.val)) := by
        have ht : mirrorDoubleRight E q (intrinsicCompletionInclusion U y) ∈
            Metric.ball (mirrorDoubleLeft E q ξ) r := by rw [he']; exact (a ⟨x,hxc⟩).property.trans_le hss
        have hEq : (⟨x.val,(a ⟨x,hxc⟩).property.trans_le hss⟩ : Metric.ball (mirrorDoubleLeft E q ξ) r) =
          ⟨_,ht⟩ := Subtype.ext he'.symm
        rw [hEq,hR,← he',mirrorDoubleFold_right]
      exact hmatch.trans (q32_conjugateRigid_apply g.symm _).symm
    · have he' : mirrorDoubleLeft E q (intrinsicCompletionInclusion U y) = x.val := he
      have ht : mirrorDoubleLeft E q (intrinsicCompletionInclusion U y) ∈
          Metric.ball (mirrorDoubleLeft E q ξ) r := by rw [he']; exact (a ⟨x,hxc⟩).property.trans_le hss
      have hEq : (⟨x.val,(a ⟨x,hxc⟩).property.trans_le hss⟩ : Metric.ball (mirrorDoubleLeft E q ξ) r) =
          ⟨_,ht⟩ := Subtype.ext he'.symm
      rw [hEq,hL]
      change g.symm.apply _ = g.symm.apply (mirrorDoubleFold E q x.val)
      rw [← he',mirrorDoubleFold_left]
  · have hcenter : mirrorDoubleLeft E q ξ = mirrorDoubleRight E q ξ := by
      apply mirrorDouble_glue_boundary E q ⟨ξ, ?_⟩
      intro hh
      obtain ⟨y,hy⟩ := hh
      exact hzL ⟨y,by change mirrorDoubleLeft E q (intrinsicCompletionInclusion U y) = _; rw [hy,hz]⟩
    have hbpos (y : IntrinsicCompletion U) :
        intrinsicCompletionPosition U y ∈ E.mirrors ↔ y ∈ intrinsicCompletionBoundary U := by
      constructor
      · intro h hmem
        have hm := (intrinsicCompletion_range_eq_preimage U) ▸ hmem
        exact (vacantComponent_subset E q hm) h
      · exact E.completionBoundary_position_mem_mirrors q y
    have hclass (x : Q32DoubleRegular E q) (hx : x ∈ c.source) :
        mirrorDoubleFold E q x.val = g.apply (q32_seamHalfFold b₀ (c x)) ∧
          (mirrorDoubleFold E q x.val ∈ E.mirrors ↔ (c x).im = 0) := by
      have hxC : x.val ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q) := by
        rw [mirrorDouble_cover E q]
        trivial
      have hxb := (a ⟨x,hx⟩).property.trans_le hss
      rcases hxC with ⟨y,hy⟩ | ⟨y,hy⟩
      · have hb : mirrorDoubleLeft E q y ∈ Metric.ball (mirrorDoubleLeft E q ξ) r := by
          rw [hy]; exact hxb
        have he : (⟨x.val,hxb⟩ : Metric.ball (mirrorDoubleLeft E q ξ) r) = ⟨_,hb⟩ :=
          Subtype.ext hy.symm
        obtain ⟨hsign,hbnd⟩ := hside y hb
        rw [hc x hx,he,hL,← hy,mirrorDoubleFold_left,q32_seamHalfFold_left b₀ _ hsign,g.apply_symm_apply]
        exact ⟨rfl,(hbpos y).trans hbnd⟩
      · have hb : mirrorDoubleRight E q y ∈ Metric.ball (mirrorDoubleLeft E q ξ) r := by
          rw [hy]; exact hxb
        have he : (⟨x.val,hxb⟩ : Metric.ball (mirrorDoubleLeft E q ξ) r) = ⟨_,hb⟩ :=
          Subtype.ext hy.symm
        have hb' : mirrorDoubleLeft E q y ∈ Metric.ball (mirrorDoubleLeft E q ξ) r := by
          change dist (mirrorDoubleLeft E q y) (mirrorDoubleLeft E q ξ) < r
          rw [(mirrorDoubleLeft_isometry E q).dist_eq]
          change dist (mirrorDoubleRight E q y) (mirrorDoubleLeft E q ξ) < r at hb
          rw [hcenter,(mirrorDoubleRight_isometry E q).dist_eq] at hb
          exact hb
        obtain ⟨hsign,hbnd⟩ := hside y hb'
        rw [hc x hx,he,hR,← hy,mirrorDoubleFold_right,q32_seamHalfFold_right b₀ _ hsign,g.apply_symm_apply]
        exact ⟨rfl,(hbpos y).trans (by simpa [Complex.star_def,Complex.conj_im] using hbnd)⟩
    have hc0 : c z = 0 := by
      rw [hc z (Metric.mem_ball_self hs)]
      have he : (⟨z.val,(a ⟨z,Metric.mem_ball_self hs⟩).property.trans_le hss⟩ :
          Metric.ball (mirrorDoubleLeft E q ξ) r) = ⟨mirrorDoubleLeft E q ξ,Metric.mem_ball_self hr⟩ :=
        Subtype.ext hz.symm
      rwa [he]
    refine ⟨⟨A,Metric.mem_ball_self hs,hc0,g,b₀,i,?_,hline,
      fun x hx => (hclass x hx).1,fun x hx => (hclass x hx).2⟩⟩
    rw [← hz,mirrorDoubleFold_left]
    exact hi

theorem q32_actualSeamChart_exists (z : Q32DoubleRegular E q)
    (hzL : z ∉ q32_sheetRegion E q true) (hzR : z ∉ q32_sheetRegion E q false) :
    ∃ A : Q32SheetwiseChart (q32_sheetRegion E q) (q32_sheetCoord E q), z ∈ A.chart.source := by
  obtain ⟨A⟩ := q32_actualSeamChart_withFold E q z hzL hzR
  exact ⟨A.data,A.center⟩

#print axioms q32_actualSeamChart_withFold
#print axioms q32_actualSeamChart_exists
end Q32Legacy
