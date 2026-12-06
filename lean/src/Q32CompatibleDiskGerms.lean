import Q32DiskSignedMotion
import Q32MetricDiskChart

noncomputable section
open Set
namespace Q32.FlatSurface.FourierParallel

private theorem signed_germ_unique
    (W : Set Plane) (hW : IsOpen W) (z : Plane) (hz : z ∈ W)
    (a b d : OrientedRigidMotion) (s t : Bool)
    (h : ∀ y ∈ W,
      b.apply (if t then star y else y) = d.apply (a.apply (if s then star y else y))) :
    s = t := by
  have no_overlap (g k : OrientedRigidMotion)
      (he : ∀ y ∈ W, g.apply y = k.apply (star y)) : False := by
    obtain ⟨ε, heps, hb⟩ := Metric.isOpen_iff.mp hW z hz
    let r : ℝ := ε/2
    have hr : 0 < r := half_pos heps
    have hre : r < ε := half_lt_self heps
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h₁ : z + (r : ℂ) ∈ W := hb (by
      simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr] using hre)
    have h₂ : z + (r : ℂ)*Complex.I ∈ W := hb (by
      simpa [Metric.mem_ball, dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr] using hre)
    let q : ℂ := g.rotation
    let l : ℂ := k.rotation
    have ha : ∀ y ∈ W, q * y + g.translation = l * star y + k.translation := he
    have h0 := ha z hz
    have h1 := ha _ h₁
    have h2 := ha _ h₂
    simp [mul_add, mul_comm] at h0 h1 h2
    have hfirst : l * (r : ℂ) = q * r := by linear_combination h0 - h1
    have hqe : l = q := (mul_left_inj' hrne).mp hfirst
    rw [hqe] at h0 h2
    have hprod : q * (r : ℂ) * Complex.I = 0 := by linear_combination (h2 - h0) / 2
    exact (mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) hrne) Complex.I_ne_zero) hprod
  cases s <;> cases t
  · rfl
  · exact (no_overlap (d.comp a) b fun y hy => by
      simpa only [Bool.false_eq_true, if_false, if_true, OrientedRigidMotion.comp_apply]
        using (h y hy).symm).elim
  · exact (no_overlap b (d.comp a) fun y hy => by
      simpa only [Bool.false_eq_true, if_false, if_true, OrientedRigidMotion.comp_apply]
        using h y hy).elim
  · rfl

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

private structure DiskGerm
    (c : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (e : DirectionChart (RegularPart X sing)) where
  U : Set Plane
  open_U : IsOpen U
  sub : U ⊆ (c.symm.trans e.val).source
  motion : OrientedRigidMotion
  sign : Bool
  formula : ∀ z ∈ U, (c.symm.trans e.val) z =
    motion.apply (if sign then star z else z)

private theorem disk_germ_exists (surface : EuclideanConeSurface X sing)
    (c : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (hc : ∀ x ∈ c.source, ∀ y ∈ c.source, dist (c x) (c y) = dist x y)
    (e : DirectionChart (RegularPart X sing)) (z : Plane)
    (hz : z ∈ (c.symm.trans e.val).source) :
    ∃ G : DiskGerm c e, z ∈ G.U := by
  obtain ⟨W, hW, hzW, hsub, hI⟩ :=
    metricDisk_chart_overlap_isometric surface c hc e z hz
  obtain ⟨a,s,he⟩ := metricDisk_open_signed_motion W hW (c.symm.trans e.val) z hzW hI
  exact ⟨⟨W,hW,hsub,a,s,he⟩,hzW⟩

private theorem disk_germs_sign_agree
    (surface : EuclideanConeSurface X sing)
    (c : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (e f : DirectionChart (RegularPart X sing))
    (G : DiskGerm c e) (H : DiskGerm c f)
    (z : Plane) (hzG : z ∈ G.U) (hzH : z ∈ H.U) :
    G.sign = H.sign := by
  let p := c.symm z
  have he : p ∈ e.val.source := (G.sub hzG).2
  have hf : p ∈ f.val.source := (H.sub hzH).2
  obtain ⟨V, hV, hzV, _, hmotion⟩ := flatChartMotion_spec surface.regularFlat
    e.property f.property p he hf
  let L := c.symm.trans e.val
  let W := (G.U ∩ H.U) ∩ (L.source ∩ L ⁻¹' V)
  have hW : IsOpen W := (G.open_U.inter H.open_U).inter (L.isOpen_inter_preimage hV)
  have hzW : z ∈ W := ⟨⟨hzG,hzH⟩,G.sub hzG,hzV⟩
  apply signed_germ_unique W hW z hzW G.motion H.motion
    (flatChartMotion surface.regularFlat e.property f.property p he hf) G.sign H.sign
  intro y hy
  have hGy := G.formula y hy.1.1
  have hHy := H.formula y hy.1.2
  have hs := hmotion hy.2.2
  change f.val (e.val.symm (e.val (c.symm y))) = _ at hs
  have hys : c.symm y ∈ e.val.source := (G.sub hy.1.1).2
  rw [e.val.left_inv hys] at hs
  change f.val (c.symm y) = (flatChartMotion surface.regularFlat e.property f.property p he hf).apply (e.val (c.symm y)) at hs
  change f.val (c.symm y) = _ at hHy
  change e.val (c.symm y) = _ at hGy
  rwa [hHy, hGy] at hs

/-- On a preconnected metric disk one global conjugation suffices.
For every original chart and every overlap point, the disk-to-chart change
then agrees locally with an oriented rigid motion. -/
theorem metricDisk_compatible_signed_germs
    (surface : EuclideanConeSurface X sing)
    (c : OpenPartialHomeomorph (RegularPart X sing) Plane)
    (hc : ∀ x ∈ c.source, ∀ y ∈ c.source, dist (c x) (c y) = dist x y)
    (hconn : IsPreconnected c.target) :
    ∃ s : Bool, ∀ (e : DirectionChart (RegularPart X sing)) z,
      z ∈ (c.symm.trans e.val).source →
      ∃ W : Set Plane, IsOpen W ∧ z ∈ W ∧ W ⊆ (c.symm.trans e.val).source ∧
        ∃ a : OrientedRigidMotion, ∀ y ∈ W, (c.symm.trans e.val) y =
          a.apply (if s then star y else y) := by
  classical
  let C := c.target
  let e₀ (z : C) : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane (c.symm z.val), chart_mem_atlas _ _⟩
  have hg (z : C) : ∃ G : DiskGerm c (e₀ z), z.val ∈ G.U := by
    apply disk_germ_exists surface c hc
    exact ⟨z.property, mem_chart_source _ _⟩
  choose g hg using hg
  let s (z : C) := (g z).sign
  have hlocal : IsLocallyConstant s := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    refine ⟨Subtype.val ⁻¹' (g z).U, (g z).open_U.preimage continuous_subtype_val,
      hg z, ?_⟩
    intro y hy
    exact disk_germs_sign_agree surface c (e₀ y) (e₀ z) (g y) (g z) y.val (hg y) hy
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hconn
  obtain ⟨S,hS⟩ := hlocal.exists_eq_const
  refine ⟨S, ?_⟩
  intro e z hz
  obtain ⟨G,hzG⟩ := disk_germ_exists surface c hc e z hz
  let z' : C := ⟨z,hz.1⟩
  have hsame : G.sign = S :=
    (disk_germs_sign_agree surface c e (e₀ z') G (g z') z hzG (hg z')).trans (congrFun hS z')
  exact ⟨G.U,G.open_U,hzG,G.sub,G.motion,hsame ▸ G.formula⟩

/-- Correct the orientation by at most one complex conjugation. The resulting
chart is locally directly compatible with every chart in the original atlas
and keeps the exact source and target disks. -/
theorem metricDisk_oriented_auxChart
    (surface : EuclideanConeSurface X sing) (p : RegularPart X sing) (r : ℝ) (hr : 0 < r)
    (hreg : ∀ y ∈ Metric.ball p.val r, y ∉ sing)
    (E : ↥(Metric.ball p.val r) ≃ᵢ ↥(Metric.ball (0 : Plane) r)) :
    ∃ d : OpenPartialHomeomorph (RegularPart X sing) Plane,
      d.source = Metric.ball p r ∧ d.target = Metric.ball 0 r ∧
      (∀ x ∈ d.source, ∀ y ∈ d.source, dist (d x) (d y) = dist x y) ∧
      ∀ e : DirectionChart (RegularPart X sing),
        LocallyOrientedRigid (d.symm.trans e.val) (d.symm.trans e.val).source := by
  obtain ⟨c, hc, ht, hi⟩ := metricDisk_isometric_partial_chart p r hr hreg E
  have hconn : IsPreconnected c.target := by
    rw [ht]
    exact (convex_ball (0 : Plane) r).isPreconnected
  obtain ⟨s, hs⟩ := metricDisk_compatible_signed_germs surface c hi hconn
  let J : Plane ≃ₜ Plane :=
    if s then Complex.conjLIE.toHomeomorph else Homeomorph.refl Plane
  have hJ (z : Plane) : J z = (if s then star z else z) := by
    cases s <;> rfl
  have hJs (z : Plane) : J.symm z = (if s then star z else z) := by
    cases s <;> rfl
  have hJJ (z : Plane) : (if s then star (J z) else J z) = z := by
    cases s <;> simp [hJ]
  have hJmem (z : Plane) : J z ∈ c.target ↔ z ∈ c.target := by
    rw [ht, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, hJ]
    cases s <;> simp
  let D := (J.transOpenPartialHomeomorph c.symm).symm
  have hDs : D.source = c.source := rfl
  have hDt : D.target = c.target := Set.ext hJmem
  refine ⟨D,hDs.trans hc,hDt.trans ht,?_,?_⟩
  · intro x hx y hy
    change dist (J.symm (c x)) (J.symm (c y)) = dist x y
    have hj : Isometry J.symm := by
      cases s
      · exact isometry_id
      · exact Complex.conjLIE.symm.isometry
    rw [hj.dist_eq]
    exact hi x (hDs ▸ hx) y (hDs ▸ hy)
  · intro e z hz
    have hz' : J z ∈ (c.symm.trans e.val).source := by
      exact ⟨(hJmem z).mpr (hDt ▸ hz.1), hz.2⟩
    obtain ⟨W,hW,hzW,hsub,a,ha⟩ := hs e (J z) hz'
    refine ⟨J ⁻¹' W, hW.preimage J.continuous, hzW, ?_, a, ?_⟩
    · intro y hy
      have hh := hsub hy
      exact ⟨hDt.symm ▸ (hJmem y).mp hh.1,hh.2⟩
    · intro y hy
      change (c.symm.trans e.val) (J y) = a.apply y
      rw [ha (J y) hy, hJJ]

#print axioms metricDisk_oriented_auxChart
#print axioms metricDisk_compatible_signed_germs
end Q32.FlatSurface.FourierParallel
