import GeometryMirrorCrossing
import FoundationConeGeodesics

/-! C079: the actual sign sectors, in one oriented Euclidean polar frame.
Only the last theorem is public. No completion or doubled-cone identification. -/

noncomputable section
open Set
namespace Q32Legacy


/-- Strict counterpart of the existing closed-sector half-plane criterion. -/
private theorem crossing_open_sector_iff (β : ℝ) (hβ : 0 < β) (hπ : β < Real.pi)
    (z : Plane) : z ∈ conePlaneSector 0 β ↔
      0 < z.im ∧ 0 < z.re * Real.sin β - z.im * Real.cos β := by
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hs : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 hπ)
    have hs' : 0 < Real.sin (β - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [Real.sin_sub] at hs'
    have hm := mul_pos hr' hs'
    constructor
    · exact mul_pos hr' hs
    · change 0 < (r : ℝ) * Real.cos θ * Real.sin β -
        (r : ℝ) * Real.sin θ * Real.cos β
      nlinarith
  · rintro ⟨him, hcross⟩
    have hz : z ∈ coneClosedPlaneSector 0 β :=
      (coneClosedPlaneSector_zero_iff hβ hπ z).2 ⟨him.le, hcross.le⟩
    obtain ⟨r, θ, hθ, hrepr⟩ := hz
    have hr : 0 < (r : ℝ) := by
      have h := him
      rw [hrepr] at h
      change 0 < (r : ℝ) * Real.sin θ at h
      by_contra hn
      have hr0 : (r : ℝ) = 0 := by linarith [NNReal.coe_nonneg r]
      rw [hr0, zero_mul] at h
      exact (lt_irrefl 0) h
    have hθ0 : 0 < θ := by
      by_contra hn
      have heq : θ = 0 := by linarith [hθ.1]
      rw [hrepr, heq] at him
      simp [coneSectorPolar] at him
    have hθβ : θ < β := by
      by_contra hn
      have heq : θ = β := by linarith [hθ.2]
      rw [hrepr, heq] at hcross
      simp only [coneSectorPolar] at hcross
      nlinarith
    exact ⟨r, by exact_mod_cast hr, θ, ⟨hθ0, hθβ⟩, hrepr⟩

/-- Actual ambient closure, including vertex, both rays, and the outer arc. -/
private theorem crossing_truncated_sector_closure (β : ℝ)
    (hβ : 0 < β) (hπ : β < Real.pi) (r : ℝ) (hr : 0 < r) :
    closure (Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β) =
      Metric.closedBall (0 : Plane) r ∩ coneClosedPlaneSector 0 β := by
  have hclosedSector : IsClosed (coneClosedPlaneSector 0 β) := by
    have heq : coneClosedPlaneSector 0 β =
        {z : Plane | 0 ≤ z.im} ∩
          {z : Plane | 0 ≤ z.re * Real.sin β - z.im * Real.cos β} := by
      ext z
      exact coneClosedPlaneSector_zero_iff hβ hπ z
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const
        ((Complex.continuous_re.mul continuous_const).sub
          (Complex.continuous_im.mul continuous_const)))
  let q : NNReal := ⟨r / 2, by positivity⟩
  let w : Plane := coneSectorPolar q (β / 2)
  have hwsector : w ∈ conePlaneSector 0 β := by
    refine ⟨q, ?_, β / 2, ⟨by linarith, by linarith⟩, rfl⟩
    change 0 < r / 2
    linarith
  have hwnorm : ‖w‖ = r / 2 := by
    dsimp [w]
    rw [coneSectorPolar_eq_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    simp [q, Real.norm_eq_abs]
    rfl
  have hwball : w ∈ Metric.ball (0 : Plane) r := by
    rw [Metric.mem_ball, dist_zero_right, hwnorm]
    linarith
  have hwstrict := (crossing_open_sector_iff β hβ hπ w).mp hwsector
  apply Subset.antisymm
  · apply closure_minimal ?_ (Metric.isClosed_closedBall.inter hclosedSector)
    intro z hz
    refine ⟨Metric.ball_subset_closedBall hz.1, ?_⟩
    exact (coneClosedPlaneSector_zero_iff hβ hπ z).2
      ⟨((crossing_open_sector_iff β hβ hπ z).1 hz.2).1.le,
       ((crossing_open_sector_iff β hβ hπ z).1 hz.2).2.le⟩
  · intro z hz
    have hzclosed := (coneClosedPlaneSector_zero_iff hβ hπ z).1 hz.2
    have hwinterior : w ∈ interior (Metric.closedBall (0 : Plane) r) := by
      rw [interior_closedBall _ (ne_of_gt hr)]
      exact hwball
    have hballseg := (convex_closedBall (0 : Plane) r).openSegment_self_interior_subset_interior
      hz.1 hwinterior
    have hseg : openSegment ℝ z w ⊆ Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β := by
      intro x hx
      constructor
      · have hx' := hballseg hx
        rwa [interior_closedBall _ (ne_of_gt hr)] at hx'
      · rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        apply (crossing_open_sector_iff β hβ hπ _).2
        simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
          smul_eq_mul]
        constructor
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hzclosed.1)
            (mul_pos hb hwstrict.1)
        · have hz' := mul_nonneg ha.le hzclosed.2
          have hw' := mul_pos hb hwstrict.2
          nlinarith
    exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ z w))

/-- Change a negative-side label by a half-turn, not by reflection. -/
private def crossingPositiveFrame (g : OrientedRigidMotion) (a : Bool) :
    OrientedRigidMotion :=
  if a = true then g else g.comp ⟨(Real.pi : Real.Angle), 0⟩

private theorem crossing_positive_frame_spec (g : OrientedRigidMotion) (a : Bool) :
    (crossingPositiveFrame g a).apply 0 = g.apply 0 ∧
    (crossingPositiveFrame g a).apply '' {z : Plane | z.im = 0} =
      g.apply '' {z : Plane | z.im = 0} ∧
    orientedLineSide g a =
      (crossingPositiveFrame g a).apply '' {z : Plane | 0 < z.im} := by
  let R : OrientedRigidMotion := ⟨(Real.pi : Real.Angle), 0⟩
  have hR (z : Plane) : R.apply z = -z := by
    simp [R, OrientedRigidMotion.apply, OrientedRigidMotion.rotation]
  have himage (s : Set Plane) (x : Plane) :
      x ∈ g.apply '' s ↔ g.symm.apply x ∈ s := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨g.symm.apply x, hx, g.apply_symm_apply x⟩
  cases a with
  | false =>
    have hf : crossingPositiveFrame g false = g.comp R := by
      simp [crossingPositiveFrame, R]
    rw [hf]
    refine ⟨?_, ?_, ?_⟩
    · simp [hR]
    · ext x
      simp only [OrientedRigidMotion.comp_apply, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨-y, by simpa using hy, by simp [hR]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨-y, by simpa using hy, by simp [hR]⟩
    · ext x
      simp only [orientedLineSide, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq,
        OrientedRigidMotion.comp_apply, Set.mem_image]
      constructor
      · intro hx
        refine ⟨-(g.symm.apply x), ?_, ?_⟩
        · simpa using hx
        · simp [hR]
      · rintro ⟨y, hy, hxy⟩
        have : g.symm.apply x = -y := by
          rw [← hxy, hR, OrientedRigidMotion.symm_apply_apply]
        simpa [this] using hy
  | true =>
    have hf : crossingPositiveFrame g true = g := by simp [crossingPositiveFrame]
    rw [hf]
    refine ⟨rfl, rfl, ?_⟩
    ext x
    rw [himage]
    simp [orientedLineSide]

/-- Relative angle comes from the actual two rigid rotations. Distinct lines
exclude both zero and pi; no angle or nonempty sector is assumed. -/
private theorem crossing_relative_angle (G H : OrientedRigidMotion) (p : Plane)
    (hG : G.apply 0 = p) (hH : H.apply 0 = p)
    (hne : G.apply '' {z : Plane | z.im = 0} ≠
      H.apply '' {z : Plane | z.im = 0}) :
    ∃ α : ℝ, -Real.pi < α ∧ α < Real.pi ∧ Real.sin α ≠ 0 ∧
      ∀ z : Plane, (H.symm.apply (G.apply z)).im =
        z.im * Real.cos α - z.re * Real.sin α := by
  let K : OrientedRigidMotion := H.symm.comp G
  let θ : Real.Angle := -K.angle
  have hK0 : K.apply 0 = 0 := by
    dsimp [K]
    rw [OrientedRigidMotion.comp_apply, hG, ← hH, OrientedRigidMotion.symm_apply_apply]
  have htrans : K.translation = 0 := by
    simpa [OrientedRigidMotion.apply] using hK0
  have happly (z : Plane) : K.apply z = (K.rotation : ℂ) * z := by
    simp [OrientedRigidMotion.apply, htrans]
  have hre : (K.rotation : ℂ).re = Real.cos θ.toReal := by
    simp [OrientedRigidMotion.rotation, Real.Angle.coe_toCircle, θ,
      Real.Angle.cos_toReal]
  have him : (K.rotation : ℂ).im = -Real.sin θ.toReal := by
    simp [OrientedRigidMotion.rotation, Real.Angle.coe_toCircle, θ,
      Real.Angle.sin_toReal]
  have hne_im : (K.rotation : ℂ).im ≠ 0 := by
    intro hi
    let L : Set Plane := {z : Plane | z.im = 0}
    have hKL : K.apply '' L = L := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        change (K.apply v).im = 0
        change v.im = 0 at hv
        simp [happly, Complex.mul_im, hi, hv]
      · intro hw
        change w.im = 0 at hw
        refine ⟨(K.rotation : ℂ)⁻¹ * w, ?_, ?_⟩
        · change ((K.rotation : ℂ)⁻¹ * w).im = 0
          simp [Complex.mul_im, Complex.inv_im, hi, hw]
        · simp [happly, Circle.coe_ne_zero]
    have heq : G.apply = H.apply ∘ K.apply := by
      funext z
      simp [K]
    apply hne
    change G.apply '' L = H.apply '' L
    rw [heq, Set.image_comp, hKL]
  have hsin : Real.sin θ.toReal ≠ 0 := by
    intro hs
    apply hne_im
    rw [him, hs, neg_zero]
  have hlt : θ.toReal < Real.pi := by
    apply lt_of_le_of_ne (Real.Angle.toReal_le_pi θ)
    intro he
    apply hsin
    rw [he, Real.sin_pi]
  refine ⟨θ.toReal, Real.Angle.neg_pi_lt_toReal θ, hlt, hsin, ?_⟩
  intro z
  rw [← OrientedRigidMotion.comp_apply]
  change (K.apply z).im = _
  rw [happly, Complex.mul_im, hre, him]
  ring

/-- The two principal-angle cases give an actual rotation and a short sector. -/
private theorem crossing_principal_angle_model (α : ℝ)
    (hlo : -Real.pi < α) (hhi : α < Real.pi) (hsin : Real.sin α ≠ 0) :
    ∃ β : ℝ, 0 < β ∧ β < Real.pi ∧ ∃ v : OrientedRigidMotion,
      v.apply 0 = 0 ∧
      {z : Plane | 0 < z.im ∧
        0 < z.im * Real.cos α - z.re * Real.sin α} =
        v.apply '' conePlaneSector 0 β := by
  have ha0 : α ≠ 0 := by
    intro h
    subst α
    exact hsin Real.sin_zero
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have hb0 : 0 < Real.pi + α := by linarith
    have hbπ : Real.pi + α < Real.pi := by linarith
    refine ⟨Real.pi + α, hb0, hbπ, OrientedRigidMotion.one, ?_, ?_⟩
    · simp
    · ext z
      simp only [OrientedRigidMotion.one_apply, Set.image_id', Set.mem_setOf_eq]
      rw [crossing_open_sector_iff _ hb0 hbπ]
      rw [Real.sin_add, Real.cos_add]
      simp only [Real.sin_pi, Real.cos_pi, zero_mul, neg_one_mul, zero_add, sub_zero]
      have hid : z.re * -Real.sin α - z.im * -Real.cos α =
          z.im * Real.cos α - z.re * Real.sin α := by ring
      rw [hid]
  · have hb0 : 0 < Real.pi - α := by linarith
    have hbπ : Real.pi - α < Real.pi := by linarith
    let v : OrientedRigidMotion := ⟨(α : Real.Angle), 0⟩
    have hv0 : v.apply 0 = 0 := by simp [v, OrientedRigidMotion.apply]
    have hcoord (w : Plane) :
        (v.apply w).re = Real.cos α * w.re - Real.sin α * w.im ∧
        (v.apply w).im = Real.cos α * w.im + Real.sin α * w.re := by
      simp [v, OrientedRigidMotion.apply, OrientedRigidMotion.rotation,
        Complex.exp_mul_I, Complex.mul_re, Complex.mul_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_comm]
    have hsq : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hsector (w : Plane) :
        (0 < (v.apply w).im ∧
          0 < (v.apply w).im * Real.cos α - (v.apply w).re * Real.sin α) ↔
        w ∈ conePlaneSector 0 (Real.pi - α) := by
      rw [crossing_open_sector_iff _ hb0 hbπ, Real.sin_sub, Real.cos_sub]
      simp only [Real.sin_pi, Real.cos_pi, zero_mul, neg_one_mul, zero_sub, neg_neg]
      rw [(hcoord w).1, (hcoord w).2]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith [hsq]
    refine ⟨Real.pi - α, hb0, hbπ, v, hv0, ?_⟩
    ext z
    constructor
    · intro hz
      refine ⟨v.symm.apply z, ?_, v.apply_symm_apply z⟩
      apply (hsector (v.symm.apply z)).mp
      simpa only [OrientedRigidMotion.apply_symm_apply, Set.mem_setOf_eq] using hz
    · rintro ⟨w, hw, rfl⟩
      exact (hsector w).mpr hw

/-- Compose only genuine oriented rigid motions; the result is radius-independent. -/
private theorem crossing_halfplanes_polar (g h : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p)
    (hne : g.apply '' {z : Plane | z.im = 0} ≠ h.apply '' {z : Plane | z.im = 0})
    (a b : Bool) :
    ∃ β : ℝ, 0 < β ∧ β < Real.pi ∧ ∃ k : OrientedRigidMotion,
      k.apply 0 = p ∧
      orientedLineSide g a ∩ orientedLineSide h b = k.apply '' conePlaneSector 0 β := by
  let G := crossingPositiveFrame g a
  let H := crossingPositiveFrame h b
  have hG := crossing_positive_frame_spec g a
  have hH := crossing_positive_frame_spec h b
  have hcenterG : G.apply 0 = p := hG.1.trans hg
  have hcenterH : H.apply 0 = p := hH.1.trans hh
  have hlines : G.apply '' {z : Plane | z.im = 0} ≠
      H.apply '' {z : Plane | z.im = 0} := by
    simpa only [G, H, hG.2.1, hH.2.1] using hne
  obtain ⟨α, hlo, hhi, hsin, hangle⟩ :=
    crossing_relative_angle G H p hcenterG hcenterH hlines
  obtain ⟨β, hβ, hπ, v, hv, hmodel⟩ :=
    crossing_principal_angle_model α hlo hhi hsin
  have hside : orientedLineSide g a ∩ orientedLineSide h b =
      G.apply '' {z : Plane | 0 < z.im ∧
        0 < z.im * Real.cos α - z.re * Real.sin α} := by
    rw [hG.2.2, hH.2.2]
    ext w
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyEq⟩⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have heq : H.symm.apply (G.apply x) = y := by
        have he := (congrArg H.symm.apply hyEq).symm
        change H.symm.apply (G.apply x) = H.symm.apply (H.apply y) at he
        simpa only [OrientedRigidMotion.symm_apply_apply] using he
      rw [← hangle x, heq]
      exact hy
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, H.symm.apply (G.apply x), ?_, H.apply_symm_apply _⟩
      change 0 < (H.symm.apply (G.apply x)).im
      rw [hangle]
      exact hx'
  refine ⟨β, hβ, hπ, G.comp v, ?_, ?_⟩
  · simpa only [OrientedRigidMotion.comp_apply, hv] using hcenterG
  · rw [hside, hmodel, Set.image_image]
    simp only [OrientedRigidMotion.comp_apply]

/-- A rigid frame commutes with every concentric disk truncation. -/
private theorem crossing_rigid_truncation (g h k : OrientedRigidMotion) (p : Plane)
    (a b : Bool) (β : ℝ) (hk : k.apply 0 = p)
    (hs : orientedLineSide g a ∩ orientedLineSide h b =
      k.apply '' conePlaneSector 0 β) (r : ℝ) :
    crossingSector g h p r a b =
      k.apply '' (Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β) := by
  have hball : k.apply '' Metric.ball (0 : Plane) r = Metric.ball p r := by
    have h := k.toIsometryEquiv.image_ball (0 : Plane) r
    change k.apply '' Metric.ball (0 : Plane) r = Metric.ball (k.apply 0) r at h
    simpa only [hk] using h
  rw [crossingSector, Set.inter_assoc, hs, ← hball, ← Set.image_inter k.isometry.injective]

/-- The exact C079 Pi: the same beta and rigid motion work for every radius. -/
theorem crossingSector_polar_model (g h : OrientedRigidMotion) (p : Plane)
    (hg : g.apply 0 = p) (hh : h.apply 0 = p)
    (hne : g.apply '' {z : Plane | z.im = 0} ≠ h.apply '' {z : Plane | z.im = 0})
    (a b : Bool) :
    ∃ β : ℝ, 0 < β ∧ β < Real.pi ∧ ∃ k : OrientedRigidMotion,
      k.apply 0 = p ∧
      (orientedLineSide g a ∩ orientedLineSide h b = k.apply '' conePlaneSector 0 β) ∧
      ∀ r : ℝ, 0 < r →
        crossingSector g h p r a b =
          k.apply '' (Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β) ∧
        closure (crossingSector g h p r a b) =
          k.apply '' (Metric.closedBall (0 : Plane) r ∩ coneClosedPlaneSector 0 β) := by
  obtain ⟨β, hβ, hπ, k, hk, hs⟩ := crossing_halfplanes_polar g h p hg hh hne a b
  refine ⟨β, hβ, hπ, k, hk, hs, ?_⟩
  intro r hr
  have htrunc := crossing_rigid_truncation g h k p a b β hk hs r
  refine ⟨htrunc, ?_⟩
  rw [htrunc]
  have himage := k.toIsometryEquiv.toHomeomorph.image_closure
    (Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β)
  change k.apply '' closure (Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β) =
    closure (k.apply '' (Metric.ball (0 : Plane) r ∩ conePlaneSector 0 β)) at himage
  rw [← himage, crossing_truncated_sector_closure β hβ hπ r hr]

#print axioms crossing_open_sector_iff
#print axioms crossing_truncated_sector_closure
#print axioms crossing_positive_frame_spec
#print axioms crossing_relative_angle
#print axioms crossing_principal_angle_model
#print axioms crossing_halfplanes_polar
#print axioms crossing_rigid_truncation
#print axioms crossingSector_polar_model
end Q32Legacy
