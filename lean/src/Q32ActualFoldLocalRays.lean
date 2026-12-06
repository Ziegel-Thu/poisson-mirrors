import Q32SeamFoldRays
import Q32FoldRayGerms

noncomputable section
open Classical Set Filter Topology
open scoped NNReal Topology
namespace Q32.Geometry
open FlatSurface Billiard

variable (E : MirrorEnvironment) [Finite E.Index]
    [Nonempty (q32_legacyEnvironment E).Index] [Fact (Q32Legacy.GeneralPosition (q32_legacyEnvironment E))]
    (q : Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent (q32_legacyEnvironment E) q))]

local notation "M" => q32_legacyEnvironment E

def q32_foldedForward (P : Q32Legacy.Q32AtlasStraightPath M q) : ℝ≥0 → Plane :=
  fun a => P.folded a

theorem q32_actualFold_offRay (P : Q32Legacy.Q32AtlasStraightPath M q) (a : ℝ≥0)
    (ha : P.folded a ∉ E.mirrors) :
    ∃ α, Q32BothRay (q32_foldedForward E q P) a α := by
  let z := P.path a
  have hz : ∃ b, z ∈ Q32Legacy.q32_sheetRegion M q b := by
    have hv : z.val ∈ range (Q32Legacy.mirrorDoubleLeft M q) ∪ range (Q32Legacy.mirrorDoubleRight M q) := by
      rw [Q32Legacy.mirrorDouble_cover M q]
      trivial
    obtain ⟨b,y,hy⟩ : ∃ (b : Bool) (y : Q32Legacy.IntrinsicCompletion (Q32Legacy.vacantComponent M q)),
        Q32Legacy.q32_sheetCopy M q b y = z.val := by
      rcases hv with ⟨y,hy⟩ | ⟨y,hy⟩
      · exact ⟨true,y,hy⟩
      · exact ⟨false,y,hy⟩
    have hinside : y ∈ range (Q32Legacy.intrinsicCompletionInclusion (Q32Legacy.vacantComponent M q)) := by
      by_contra he
      apply ha
      change Q32Legacy.mirrorDoubleFold M q z.val ∈ (M).mirrors
      rw [← hy,Q32Legacy.q32_sheetCopy_fold]
      exact Q32Legacy.MirrorEnvironment.completionBoundary_position_mem_mirrors M q y he
    obtain ⟨x,hx⟩ := hinside
    refine ⟨b,x,?_⟩
    change Q32Legacy.q32_sheetCopy M q b (Q32Legacy.intrinsicCompletionInclusion _ x) = z.val
    rw [hx,hy]
  obtain ⟨b,hb⟩ := hz
  let A := Q32Legacy.q32_actualSheetChart M q b
  have hza : P.path a ∈ A.chart.source := Q32Legacy.q32_actualSheetBaseChart_source M q b ▸ hb
  obtain ⟨θ,hθ⟩ := P.affine a A hza
  have hh : ContinuousAt (fun t : ℝ≥0 => (t : ℝ)-(a : ℝ)) a :=
    (continuous_subtype_val.sub continuous_const).continuousAt
  have hL := (show Tendsto (fun t : ℝ≥0 => (t : ℝ)-(a : ℝ)) (𝓝 a) (𝓝 0) by
    have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)-(a : ℝ)) (𝓝 a) (𝓝 ((a : ℝ)-(a : ℝ))) := hh
    simpa only [sub_self] using ht).eventually hθ
  refine ⟨if b then θ else -θ,?_⟩
  unfold Q32BothRay
  filter_upwards [hL] with t ht
  rw [sub_add_cancel] at ht
  have hb' : P.path t ∈ Q32Legacy.q32_sheetRegion M q b :=
    Q32Legacy.q32_actualSheetBaseChart_source M q b ▸ ht.1
  have hf (u : ℝ) (hu : P.path u ∈ Q32Legacy.q32_sheetRegion M q b) :
      A.chart (P.path u) = Q32Legacy.q32_sheetCoord M q b (P.path u) :=
    Q32Legacy.q32_actualSheetBaseChart_apply M q b _ hu
  rw [hf _ hb',hf _ hb] at ht
  rcases ht with ⟨_,he⟩
  cases b
  · have he' := congrArg (star : ℂ → ℂ) he
    simp only [Q32Legacy.q32_sheetCoord,Bool.false_eq_true,ite_false,star_add,star_star,star_smul,
      star_trivial] at he'
    change P.folded t = P.folded a + ((t : ℝ)-(a : ℝ)) • velocity (-θ)
    rw [q32_velocity_neg]
    exact he'
  · exact he

theorem q32_actualFold_bounceRays (P : Q32Legacy.Q32AtlasStraightPath M q)
    (h0 : P.folded 0 ∉ E.mirrors) (a : ℝ≥0) (ha : P.folded a ∈ E.mirrors) :
    ∃ (α β : Direction) (i : E.Index),
      OrdinaryContact E (P.folded a) α i ∧ β = reflect (E.mirror i).inclination α ∧
      Q32LeftRay (q32_foldedForward E q P) a α ∧ Q32RightRay (q32_foldedForward E q P) a β := by
  have hm : Q32Legacy.mirrorDoubleFold M q (P.path a).val ∈ (M).mirrors := ha
  obtain ⟨A⟩ := Q32Legacy.q32_actualSeamChart_withFold M q (P.path a)
    (Q32Legacy.q32_contact_off_sheet M q _ hm true) (Q32Legacy.q32_contact_off_sheet M q _ hm false)
  obtain ⟨θ,hθ⟩ := P.affine a A.data A.center
  have hh : ContinuousAt (fun t : ℝ≥0 => (t : ℝ)-(a : ℝ)) a :=
    (continuous_subtype_val.sub continuous_const).continuousAt
  have hloc := (show Tendsto (fun t : ℝ≥0 => (t : ℝ)-(a : ℝ)) (𝓝 a) (𝓝 0) by
    have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)-(a : ℝ)) (𝓝 a) (𝓝 ((a : ℝ)-(a : ℝ))) := hh
    simpa only [sub_self] using ht).eventually hθ
  have hloc' : ∀ᶠ t : ℝ≥0 in 𝓝 a,
      P.path t ∈ A.data.chart.source ∧ A.data.chart (P.path t) = ((t : ℝ)-(a : ℝ)) • velocity θ := by
    filter_upwards [hloc] with t ht
    rw [sub_add_cancel,A.center_zero,zero_add] at ht
    exact ht
  have hne : (velocity θ).im ≠ 0 := by
    intro he
    have hi : a ∈ interior (P.collisionSet M q) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hloc'] with t ht
      change Q32Legacy.mirrorDoubleFold M q (P.path t).val ∈ (M).mirrors
      rw [A.contact _ ht.1,ht.2,Complex.smul_im,he,smul_zero]
    have hEmpty := q32_contactInterior_empty _ (Q32Legacy.q32_straightPath_collision_closed M q P)
      (show (P.collisionSet M q)ᶜ.Nonempty from ⟨0,h0⟩)
      (Q32Legacy.q32_straight_contact_dichotomy M q P)
    simpa [hEmpty] using hi
  have hInit : P.folded a = A.motion.apply 0 := by
    have h := A.position _ A.center
    rw [A.center_zero] at h
    change Q32Legacy.mirrorDoubleFold M q (P.path a).val = _
    rw [h]
    simp [Q32Legacy.q32_seamHalfFold,apply_ite]
  have hframe := q32_frameInclination (E.mirror A.mirror) A.motion A.line
  obtain ⟨α,β,hNon,hRefl,hpast,hfuture⟩ :=
    q32_seam_fold_two_rays A.motion A.side θ hne _ hframe
  have hv : P.folded a ∉ (M).vertices := by
    intro h
    exact (P.path a).property ((Q32Legacy.q32_actualDoubleSingular_mem M q _).mpr h)
  have hother (j : E.Index) (hj : j ≠ A.mirror) : P.folded a ∉ (E.mirror j).carrier := by
    intro h
    have hi : P.folded a ∈ ((M).mirror A.mirror).carrier := by
      rw [Q32Legacy.foundationSegment_carrier_eq]
      exact Or.inr A.contact_interior
    exact hv (Or.inr ⟨j,A.mirror,hj,h,hi⟩)
  refine ⟨α,β,A.mirror,⟨A.contact_interior,hother,hNon⟩,hRefl,?_,?_⟩
  · unfold Q32LeftRay
    filter_upwards [hloc'] with t ht hta
    change Q32Legacy.mirrorDoubleFold M q (P.path t).val = ray (P.folded a,α) _
    rw [A.position _ ht.1,ht.2,hInit]
    exact hpast _ (sub_neg.mpr (NNReal.coe_lt_coe.mpr hta))
  · unfold Q32RightRay
    filter_upwards [hloc'] with t ht hta
    change Q32Legacy.mirrorDoubleFold M q (P.path t).val = ray (P.folded a,β) _
    rw [A.position _ ht.1,ht.2,hInit]
    exact hfuture _ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hta))

#print axioms q32_actualFold_offRay
#print axioms q32_actualFold_bounceRays
end Q32.Geometry
