import Q32GluedBallCharts
import Q32NonemptyDoubleFrontier

noncomputable section
open Classical Set
namespace Q32Legacy

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

def Q32ExactCompletionHalfModel
    (x : IntrinsicCompletion (vacantComponent E q)) : Prop :=
  ∃ (β : ℝ) (hβ : 0 < β) (R : ℝ) (hR : 0 < R),
    letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
    ∃ F : Metric.ball x R ≃ᵢ Q32ConeClosedHalfBall β R,
      (F ⟨x,Metric.mem_ball_self hR⟩).val = coneRawVertex (2*β) ∧
      ∀ u : Metric.ball x R,
        u.val ∈ intrinsicCompletionBoundary (vacantComponent E q) ↔ (F u).val ∈ q32ConeBanks β

def Q32ExactEndpointHalfModels : Prop :=
  ∀ (i : E.Index) (p : Plane), p ∈ (E.mirror i).endpoints →
    ∀ x : IntrinsicCompletion (vacantComponent E q),
      intrinsicCompletionPosition (vacantComponent E q) x = p → Q32ExactCompletionHalfModel E q x

def Q32ExactCrossingHalfModels : Prop :=
  ∀ (i j : E.Index), i ≠ j → ∀ p : Plane,
    p ∈ (E.mirror i).carrier → p ∈ (E.mirror j).carrier →
    ∀ x : IntrinsicCompletion (vacantComponent E q),
      intrinsicCompletionPosition (vacantComponent E q) x = p → Q32ExactCompletionHalfModel E q x

theorem q32_actual_liftedConeBall_exists
    (hEnd : Q32ExactEndpointHalfModels E q) (hCross : Q32ExactCrossingHalfModels E q)
    (p : {z : MirrorDouble E q // z ∈ q32_actualDoubleSingular E q}) :
    Nonempty (Q32.FlatSurface.ConeBall (MirrorDouble E q) (q32_actualDoubleSingular E q) p) := by
  have hv : mirrorDoubleFold E q p.val ∈ E.vertices :=
    (q32_actualDoubleSingular_mem E q _).mp p.property
  obtain ⟨x,hx⟩ : ∃ x : IntrinsicCompletion (vacantComponent E q),
      mirrorDoubleLeft E q x = p.val := by
    have hu : p.val ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    rcases hu with hl | ⟨x,hx⟩
    · exact hl
    · have hvx : intrinsicCompletionPosition (vacantComponent E q) x ∈ E.vertices := by
        simpa only [← hx,mirrorDoubleFold_right] using hv
      have hb : x ∈ intrinsicCompletionBoundary (vacantComponent E q) := by
        intro hxu
        have hu' : intrinsicCompletionPosition (vacantComponent E q) x ∈ vacantComponent E q :=
          (show x ∈ intrinsicCompletionPosition (vacantComponent E q) ⁻¹' vacantComponent E q from
            (intrinsicCompletion_range_eq_preimage (vacantComponent E q)) ▸ hxu)
        exact (vacantComponent_subset E q hu') (q32_vertices_subset_mirrors E hvx)
      exact ⟨x,(mirrorDouble_glue_boundary E q ⟨x,hb⟩).trans hx⟩
  have hvx : intrinsicCompletionPosition (vacantComponent E q) x ∈ E.vertices := by
    simpa only [← hx,mirrorDoubleFold_left] using hv
  have hb : x ∈ intrinsicCompletionBoundary (vacantComponent E q) := by
    intro hxu
    have hu' : intrinsicCompletionPosition (vacantComponent E q) x ∈ vacantComponent E q :=
      (show x ∈ intrinsicCompletionPosition (vacantComponent E q) ⁻¹' vacantComponent E q from
        (intrinsicCompletion_range_eq_preimage (vacantComponent E q)) ▸ hxu)
    exact (vacantComponent_subset E q hu') (q32_vertices_subset_mirrors E hvx)
  have hmodel : Q32ExactCompletionHalfModel E q x := by
    rcases hvx with he | hc
    · obtain ⟨i,hi⟩ := mem_iUnion.mp he
      exact hEnd i _ hi x rfl
    · obtain ⟨i,j,hij,hi,hj⟩ := hc
      exact hCross i j hij _ hi hj x rfl
  obtain ⟨β,hβ,R,hR,F,hcen,hbanks⟩ := hmodel
  letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
  obtain ⟨L,hL,hiso⟩ := Q32.FlatSurface.q32_exists_isolated_singular_radius p
  let r := min L (R/2)
  have hr : 0 < r := lt_min hL (by positivity)
  have hrR : 2*r ≤ R := by
    have h := min_le_right L (R/2)
    change r ≤ R/2 at h
    linarith
  obtain ⟨G,hG⟩ := q32_actual_doubleConeBall_of_halfBall E q hβ x hb hR hr hrR F hcen hbanks
  have hBall : Metric.ball (mirrorDoubleLeft E q x) r = Metric.ball p.val r := congrArg (fun z => Metric.ball z r) hx
  let I : Metric.ball p.val r ≃ᵢ Metric.ball (mirrorDoubleLeft E q x) r :=
    ⟨Equiv.setCongr hBall.symm,by intro a b; rfl⟩
  let H := I.trans G
  exact ⟨Q32.FlatSurface.q32_coneBall_of_legacy_isometry p (2*β) r
    (mul_pos two_pos hβ) hr H
    (by
      change (G (I ⟨p.val,Metric.mem_ball_self hr⟩)).val = _
      have he : I ⟨p.val,Metric.mem_ball_self hr⟩ = ⟨_,Metric.mem_ball_self hr⟩ :=
        Subtype.ext hx.symm
      rw [he]
      exact hG)
    (hiso r (min_le_left _ _))⟩

#print axioms q32_actual_liftedConeBall_exists
end Q32Legacy
