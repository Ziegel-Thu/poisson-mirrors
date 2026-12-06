import Q32ActualAffineGerms
import Q32ContactDichotomy
import GeometryLocalTrace

noncomputable section
open Classical Set Filter Topology
open scoped NNReal Topology
namespace Q32Legacy
open Q32.FlatSurface

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

structure Q32AtlasStraightPath where
  path : ℝ → Q32DoubleRegular E q
  continuous_path : Continuous path
  affine : ∀ (t : ℝ) (A : Q32ActualSheetwiseChart E q), path t ∈ A.chart.source →
    ∃ θ : Q32.Direction, ∀ᶠ u : ℝ in 𝓝 0,
      path (u+t) ∈ A.chart.source ∧
      A.chart (path (u+t)) = A.chart (path t) + u • directionVector θ

variable {E q} in
def Q32AtlasStraightPath.folded (P : Q32AtlasStraightPath E q) (t : ℝ) : Plane :=
  mirrorDoubleFold E q (P.path t).val

def Q32AtlasStraightPath.collisionSet (P : Q32AtlasStraightPath E q) : Set ℝ≥0 :=
  {a | P.folded a ∈ E.mirrors}

theorem q32_contact_off_sheet (z : Q32DoubleRegular E q)
    (hz : mirrorDoubleFold E q z.val ∈ E.mirrors) (b : Bool) :
    z ∉ q32_sheetRegion E q b := by
  intro hs
  exact (vacantComponent_subset E q (q32_sheetRegion_fold_mem E q b ⟨z,hs⟩)) hz

theorem q32_straight_contact_dichotomy (P : Q32AtlasStraightPath E q) (a : ℝ≥0)
    (ha : a ∈ P.collisionSet) :
    a ∈ interior P.collisionSet ∨ ∃ V : Set ℝ≥0, IsOpen V ∧ a ∈ V ∧ V ∩ P.collisionSet ⊆ {a} := by
  have ha' : mirrorDoubleFold E q (P.path a).val ∈ E.mirrors := ha
  obtain ⟨A⟩ := q32_actualSeamChart_withFold E q (P.path a)
    (q32_contact_off_sheet E q _ ha' true) (q32_contact_off_sheet E q _ ha' false)
  obtain ⟨θ,hg⟩ := P.affine a A.data A.center
  obtain ⟨ε,hε,hεg⟩ := Metric.eventually_nhds_iff.mp hg
  let V : Set ℝ≥0 := (fun t : ℝ≥0 => (t : ℝ)) ⁻¹' Metric.ball (a : ℝ) ε
  have hV : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
  have haV : a ∈ V := Metric.mem_ball_self hε
  have hlocal (t : ℝ≥0) (ht : t ∈ V) :
      t ∈ P.collisionSet ↔ ((t : ℝ) - a) * (directionVector θ).im = 0 := by
    have hh : (t : ℝ) - a ∈ Metric.ball (0:ℝ) ε := by
      change (t : ℝ) ∈ Metric.ball (a : ℝ) ε at ht
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    have h := hεg hh
    rw [sub_add_cancel,A.center_zero,zero_add] at h
    change mirrorDoubleFold E q (P.path t).val ∈ E.mirrors ↔ _
    rw [A.contact _ h.1,h.2,Complex.smul_im,smul_eq_mul]
  by_cases hzero : (directionVector θ).im = 0
  · left
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hV.mem_nhds haV)
      (fun t ht => (hlocal t ht).mpr (by rw [hzero,mul_zero])))
  · right
    refine ⟨V,hV,haV,?_⟩
    intro t ht
    have hprod := (hlocal t ht.1).mp ht.2
    exact mem_singleton_iff.mpr (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hzero)))

theorem q32_straightPath_collision_closed (P : Q32AtlasStraightPath E q) : IsClosed P.collisionSet := by
  have hm : IsClosed E.mirrors := E.isCompact_mirrors_of_finite.isClosed
  exact hm.preimage ((mirrorDoubleFold_lipschitz E q).continuous.comp
    (continuous_subtype_val.comp (P.continuous_path.comp continuous_subtype_val)))

theorem q32_straightPath_no_gliding (P : Q32AtlasStraightPath E q) (h0 : P.folded 0 ∉ E.mirrors) :
    IsDiscrete P.collisionSet :=
  Q32.Geometry.q32_closedContactDichotomy _ (q32_straightPath_collision_closed E q P)
    ⟨0,h0⟩ (q32_straight_contact_dichotomy E q P)

theorem q32_straightPath_contacts_finite (P : Q32AtlasStraightPath E q) (h0 : P.folded 0 ∉ E.mirrors)
    (t : ℝ≥0) : (Iic t ∩ P.collisionSet).Finite := by
  have hK : IsCompact (Iic t) := (show Iic t = Icc 0 t by ext; simp).symm ▸ isCompact_Icc
  exact (hK.inter_right (q32_straightPath_collision_closed E q P)).finite
    ((q32_straightPath_no_gliding E q P h0).mono inter_subset_right)

#print axioms q32_straightPath_contacts_finite
end Q32Legacy
