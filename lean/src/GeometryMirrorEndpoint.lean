import GeometryMirrorLocalSides

/-! A finite general-position mirror environment near a free endpoint. -/

noncomputable section
open Set
open scoped ComplexOrder

namespace Q32Legacy

namespace Segment

/-- The complete ray issuing from an actual endpoint towards the other endpoint. -/
def endpointRay (s : Q32Legacy.Segment) (p : Q32Legacy.Plane) : Set Q32Legacy.Plane :=
  {z | ∃ q : Q32Legacy.Plane, q ∈ s.endpoints ∧ q ≠ p ∧
    ∃ t : ℝ, 0 ≤ t ∧ z = p + t • (q - p)}

end Segment

/-- The open disk with the entire nonnegative real ray, including 0, removed. -/
def slitDisk (R : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) R \ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}

/-- The slit disk is star-shaped about a negative real point.  The order on
complex numbers here is the real-axis partial order, so the removed upper set
is exactly the nonnegative real ray; no convexity of the slit disk is asserted. -/
theorem slitDisk_isConnected (R : ℝ) (hR : 0 < R) : IsConnected (slitDisk R) := by
  let c : ℂ := ((-R / 2 : ℝ) : ℂ)
  have hc0 : c < 0 := by
    change ((-R / 2 : ℝ) : ℂ) < 0
    rw [← Complex.ofReal_zero, Complex.real_lt_real]
    linarith
  have hcb : c ∈ Metric.ball (0 : ℂ) R := by
    change ((-R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_neg, abs_of_pos hR, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hs : StarConvex ℝ c (slitDisk R) := by
    have ht : StarConvex ℝ c (Metric.ball (0 : ℂ) R ∩ (Set.Ici (0 : ℂ))ᶜ) :=
      ((convex_ball (0 : ℂ) R).starConvex hcb).inter (starConvex_compl_Ici hc0)
    convert ht using 1
    ext z
    simp [slitDisk, Complex.nonneg_iff, eq_comm, and_comm]
  have hc : c ∈ slitDisk R := by
    refine ⟨hcb, ?_⟩
    intro hz
    have hneg : c.re < 0 := (Complex.neg_iff.mp hc0).1
    exact (not_le_of_gt hneg) hz.2
  exact (hs.isPathConnected hc).isConnected

private def endpointParameterMap (c u : Plane) : ℝ →ᵃ[ℝ] Plane :=
  AffineMap.const ℝ ℝ c + (LinearMap.toSpanSingleton ℝ Plane u).toAffineMap

private theorem endpointParameterMap_apply (c u : Plane) (r : ℝ) :
    endpointParameterMap c u r = c + r • u := by
  simp [endpointParameterMap]

/-- Choose the angular representative for which the specified endpoint is the
minus endpoint; the choice of inclination modulo π allows flipping by π. -/
private theorem oriented_endpoint (s : Segment) (p : Plane) (hp : p ∈ s.endpoints) :
    ∃ θ : ℝ, (θ : Inclination) = s.inclination ∧
      p = endpointMinusAt s.center s.length θ := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hp' : p = endpointMinusAt s.center s.length θ ∨
      p = endpointPlusAt s.center s.length θ := by
    simpa only [s.endpoints_of_angle θ hθ, endpointsAt, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hp
  rcases hp' with hm | hp'
  · exact ⟨θ, hθ, hm⟩
  · refine ⟨θ + Real.pi, ?_, ?_⟩
    · exact (AddCircle.coe_add_period Real.pi θ).trans hθ
    · simpa only [endpointMinusAt_add_pi] using hp'

/-- In an oriented endpoint frame the carrier is the actual bounded positive
parameter interval and the other endpoint is at distance the segment length. -/
private theorem endpoint_parameters (s : Segment) (p : Plane) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination)
    (hp : p = endpointMinusAt s.center s.length θ) :
    let q := endpointPlusAt s.center s.length θ
    q ∈ s.endpoints ∧ q ≠ p ∧ q - p = s.length • unitDirection θ ∧
    s.endpoints = {p, q} ∧
    s.carrier = (fun t : ℝ => p + t • unitDirection θ) '' Icc 0 s.length := by
  dsimp
  let q := endpointPlusAt s.center s.length θ
  have hne : p ≠ q := by
    rw [hp]
    exact foundationSegment_endpointsAt_ne s.center s.length θ s.length_pos
  have hd : q - p = s.length • unitDirection θ := by
    rw [hp]
    simp only [q, endpointPlusAt, endpointMinusAt, Complex.real_smul]
    push_cast
    ring
  have hend : s.endpoints = {p, q} := by
    rw [s.endpoints_of_angle θ hθ]
    simp only [endpointsAt, hp, q]
  have hc : s.carrier = segment ℝ p q := by
    rw [s.carrier_of_angle θ hθ]
    simp only [carrierAt, hp, q]
  refine ⟨?_, hne.symm, hd, hend, ?_⟩
  · change q ∈ s.endpoints
    rw [hend]; simp
  · let f := endpointParameterMap p (unitDirection θ)
    have hf (t : ℝ) : f t = p + t • unitDirection θ := endpointParameterMap_apply _ _ _
    change s.carrier = f '' Icc 0 s.length
    rw [← segment_eq_Icc (le_of_lt s.length_pos), image_segment, hf, hf, zero_smul,
      add_zero, ← hd, add_sub_cancel]
    exact hc

/-- With an oriented representative, the ray really has nonnegative coordinates. -/
private theorem endpointRay_parameter (s : Segment) (p : Plane) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination)
    (hp : p = endpointMinusAt s.center s.length θ) :
    s.endpointRay p = {z | ∃ t : ℝ, 0 ≤ t ∧ z = p + t • unitDirection θ} := by
  obtain ⟨hq, hqp, hd, hend, hc⟩ := endpoint_parameters s p θ hθ hp
  ext z
  constructor
  · rintro ⟨q', hq', hq'p, t, ht, rfl⟩
    rw [hend] at hq'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq'
    rcases hq' with hq' | hq'
    · exact (hq'p hq').elim
    · subst q'
      refine ⟨t * s.length, mul_nonneg ht (le_of_lt s.length_pos), ?_⟩
      rw [hd, smul_smul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨endpointPlusAt s.center s.length θ, hq, hqp,
      t / s.length, div_nonneg ht (le_of_lt s.length_pos), ?_⟩
    rw [hd, smul_smul, div_mul_cancel₀ _ (ne_of_gt s.length_pos)]

/-- At scales no greater than the mirror length, its carrier equals the ray. -/
private theorem endpoint_carrier_local (s : Segment) (p : Plane) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination)
    (hp : p = endpointMinusAt s.center s.length θ) (r : ℝ) (hr : r ≤ s.length) :
    s.carrier ∩ Metric.ball p r = s.endpointRay p ∩ Metric.ball p r := by
  obtain ⟨hq, hqp, hd, hend, hc⟩ := endpoint_parameters s p θ hθ hp
  have hray := endpointRay_parameter s p θ hθ hp
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    rw [hc] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨by rw [hray]; exact ⟨t, ht.1, rfl⟩, hb⟩
  · rintro ⟨hz, hb⟩
    rw [hray] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hdist : dist (p + t • unitDirection θ) p = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_unitDirection, mul_one, abs_of_nonneg ht]
    have ht' : t < r := by
      have h := Metric.mem_ball.mp hb
      rwa [hdist] at h
    refine ⟨?_, hb⟩
    rw [hc]
    exact ⟨t, ⟨ht, le_trans (le_of_lt ht') hr⟩, rfl⟩

/-- A genuine orientation-preserving isometry maps the positive axis to the
endpoint ray in the direction of the other endpoint. -/
private theorem endpoint_frame (s : Segment) (p : Plane) (θ : ℝ)
    (hθ : (θ : Inclination) = s.inclination)
    (hp : p = endpointMinusAt s.center s.length θ) :
    ∃ g : OrientedRigidMotion, g.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} = s.endpointRay p := by
  let g : OrientedRigidMotion := ⟨(θ : Real.Angle), p⟩
  have hrot : (g.rotation : ℂ) = unitDirection θ := by
    simp [g, OrientedRigidMotion.rotation, unitDirection, Complex.exp_mul_I]
  have hreal (t : ℝ) : g.apply (t : ℂ) = p + t • unitDirection θ := by
    simp [OrientedRigidMotion.apply, hrot, show g.translation = p from rfl,
      Complex.real_smul, mul_comm, add_comm]
  refine ⟨g, by simp [g, OrientedRigidMotion.apply], ?_⟩
  rw [endpointRay_parameter s p θ hθ hp]
  ext z
  constructor
  · rintro ⟨w, ⟨hw, ht⟩, rfl⟩
    have hw' : w = (w.re : ℂ) := by
      apply Complex.ext <;> simp [hw]
    refine ⟨w.re, ht, ?_⟩
    exact (congrArg g.apply hw').trans (hreal w.re)
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t : ℂ), by simp [ht], hreal t⟩

/-- Finite other carriers are closed, so a free endpoint has a ball avoiding
all of them. -/
private theorem endpoint_mirrors_local (E : MirrorEnvironment) [Finite E.Index]
    (i : E.Index) (p : Plane) (θ : ℝ)
    (hθ : (θ : Inclination) = (E.mirror i).inclination)
    (hp : p = endpointMinusAt (E.mirror i).center (E.mirror i).length θ)
    (hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier) :
    ∃ r : ℝ, 0 < r ∧
      E.mirrors ∩ Metric.ball p r = (E.mirror i).endpointRay p ∩ Metric.ball p r := by
  let other : Set Plane := ⋃ j : {j : E.Index // j ≠ i}, (E.mirror j.1).carrier
  have hclosed : IsClosed other := isClosed_iUnion_of_finite fun j => (E.mirror j.1).isClosed_carrier
  have hpnot : p ∈ otherᶜ := by
    intro hp'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp'
    exact hother j.1 j.2 hj
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p hpnot
  let r := min r₁ (E.mirror i).length
  have hr : 0 < r := lt_min hr₁ (E.mirror i).length_pos
  have hb₁ : Metric.ball p r ⊆ Metric.ball p r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hlocal := endpoint_carrier_local (E.mirror i) p θ hθ hp r (min_le_right _ _)
  refine ⟨r, hr, ?_⟩
  apply Set.Subset.antisymm
  · intro z ⟨hz, hb⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    have hji : j = i := by
      by_contra hji
      have hzo : z ∈ other := Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
      exact (hball₁ (hb₁ hb)) hzo
    subst j
    exact hlocal ▸ (show z ∈ (E.mirror i).carrier ∩ Metric.ball p r from ⟨hj, hb⟩)
  · intro z hz
    have hc : z ∈ (E.mirror i).carrier ∩ Metric.ball p r := hlocal ▸ hz
    exact ⟨Set.mem_iUnion.mpr ⟨i, hc.1⟩, hc.2⟩

namespace MirrorEnvironment

/-- A free endpoint of a finite general-position mirror family has a genuine
single-ray normal form. Component membership is asserted only on intersection. -/
theorem exists_endpoint_slit_model (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (i : E.Index) (p : Q32Legacy.Plane)
    (hp : p ∈ (E.mirror i).endpoints) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} = (E.mirror i).endpointRay p ∧
      E.mirrors ∩ Metric.ball p r = (E.mirror i).endpointRay p ∩ Metric.ball p r ∧
      E.vacant ∩ Metric.ball p r = g.apply '' Q32Legacy.slitDisk r ∧
      IsConnected (E.vacant ∩ Metric.ball p r) ∧
      ∀ q : Q32Legacy.Plane,
        ((E.vacant ∩ Metric.ball p r) ∩ Q32Legacy.vacantComponent E q).Nonempty →
        E.vacant ∩ Metric.ball p r ⊆ Q32Legacy.vacantComponent E q ∧
        ∀ x ∈ E.vacant ∩ Metric.ball p r,
          connectedComponentIn (Q32Legacy.vacantComponent E q ∩ Metric.ball p r) x =
            E.vacant ∩ Metric.ball p r := by
  obtain ⟨θ, hθ, hpθ⟩ := oriented_endpoint (E.mirror i) p hp
  have hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier := by
    intro j hji hjp
    exact Set.disjoint_left.mp (hE.endpoints_avoid_others i j hji.symm) hp hjp
  obtain ⟨r, hr, hmirror⟩ := endpoint_mirrors_local E i p θ hθ hpθ hother
  obtain ⟨g, hg0, hgray⟩ := endpoint_frame (E.mirror i) p θ hθ hpθ
  have hgball : g.apply '' Metric.ball (0 : ℂ) r = Metric.ball p r := by
    have h := g.toIsometryEquiv.image_ball (0 : ℂ) r
    change g.apply '' Metric.ball (0 : ℂ) r = Metric.ball (g.apply 0) r at h
    simpa only [hg0] using h
  have hvac : E.vacant ∩ Metric.ball p r =
      Metric.ball p r \ (E.mirror i).endpointRay p := by
    ext x
    have hm := Set.ext_iff.mp hmirror x
    simp only [Set.mem_inter_iff] at hm
    simp only [MirrorEnvironment.vacant, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_sdiff]
    tauto
  have hvac_image : E.vacant ∩ Metric.ball p r = g.apply '' slitDisk r := by
    rw [slitDisk, Set.image_sdiff g.isometry.injective, hgball, hgray]
    exact hvac
  have hconn : IsConnected (E.vacant ∩ Metric.ball p r) := by
    rw [hvac_image]
    exact (slitDisk_isConnected r hr).image g.apply g.isometry.continuous.continuousOn
  refine ⟨r, hr, g, hg0, hgray, hmirror, hvac_image, hconn, ?_⟩
  intro q hmeet
  obtain ⟨y, hyS, hyC⟩ := hmeet
  have hSC : E.vacant ∩ Metric.ball p r ⊆ vacantComponent E q := by
    have hSy : E.vacant ∩ Metric.ball p r ⊆ connectedComponentIn E.vacant y :=
      hconn.isPreconnected.subset_connectedComponentIn hyS inter_subset_left
    have heq : connectedComponentIn E.vacant q = connectedComponentIn E.vacant y :=
      connectedComponentIn_eq hyC
    change E.vacant ∩ Metric.ball p r ⊆ connectedComponentIn E.vacant q
    rw [heq]
    exact hSy
  refine ⟨hSC, ?_⟩
  intro x hx
  apply Subset.antisymm
  · exact (connectedComponentIn_mono x
      (inter_subset_inter_left _ (vacantComponent_subset E q))).trans
        (connectedComponentIn_subset _ _)
  · exact hconn.isPreconnected.subset_connectedComponentIn hx
      (fun _ hz => ⟨hSC hz, hz.2⟩)

end MirrorEnvironment

#print axioms Q32Legacy.Segment.endpointRay
#print axioms Q32Legacy.slitDisk
#print axioms Q32Legacy.slitDisk_isConnected
#print axioms Q32Legacy.endpointParameterMap
#print axioms Q32Legacy.endpointParameterMap_apply
#print axioms Q32Legacy.oriented_endpoint
#print axioms Q32Legacy.endpoint_parameters
#print axioms Q32Legacy.endpointRay_parameter
#print axioms Q32Legacy.endpoint_carrier_local
#print axioms Q32Legacy.endpoint_frame
#print axioms Q32Legacy.endpoint_mirrors_local
#print axioms Q32Legacy.MirrorEnvironment.exists_endpoint_slit_model

end Q32Legacy
