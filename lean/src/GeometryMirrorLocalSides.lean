import GeometryMirrorLocalLine
import GeometryLineSectors

/-! Actual oriented frames and local sides at an isolated mirror interior. -/

noncomputable section
open Set

namespace Q32Legacy
namespace Segment

/-- A real angle representative supplies a genuine oriented frame at a line point. -/
theorem exists_oriented_frame_at (s : Q32Legacy.Segment) (p : Q32Legacy.Plane)
    (hp : p ∈ s.supportingLine) :
    ∃ g : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0} = s.supportingLine := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hp' : ∃ a : ℝ, p = s.center + a • unitDirection θ := by
    simpa only [s.supportingLine_of_angle θ hθ, Set.mem_setOf_eq] using hp
  obtain ⟨a, ha⟩ := hp'
  let g : OrientedRigidMotion := ⟨(θ : Real.Angle), p⟩
  have hrot : (g.rotation : ℂ) = unitDirection θ := by
    simp [g, OrientedRigidMotion.rotation, unitDirection, Complex.exp_mul_I]
  have hreal (t : ℝ) : g.apply (t : ℂ) = p + t • unitDirection θ := by
    simp [OrientedRigidMotion.apply, hrot, show g.translation = p from rfl,
      Complex.real_smul, mul_comm, add_comm]
  refine ⟨g, by simp [g, OrientedRigidMotion.apply], ?_⟩
  rw [s.supportingLine_of_angle θ hθ]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w.im = 0 at hw
    have hw' : w = (w.re : ℂ) := by
      apply Complex.ext <;> simp [hw]
    rw [hw', hreal]
    refine ⟨a + w.re, ?_⟩
    rw [ha, add_smul]
    abel
  · rintro ⟨t, ht⟩
    refine ⟨((t - a : ℝ) : ℂ), by simp, ?_⟩
    rw [hreal, ha, sub_smul]
    rw [ht]
    abel

end Segment

/-- If a connected local side meets a global component, it is contained in it;
its component inside that global component and the ball stays the same. -/
private theorem side_in_vacantComponent
    (E : MirrorEnvironment) (p : Plane) (r : ℝ) (S : Set Plane)
    (hconn : IsConnected S) (hsub : S ⊆ E.vacant ∩ Metric.ball p r)
    (hlocal : ∀ x ∈ S, connectedComponentIn (E.vacant ∩ Metric.ball p r) x = S)
    (q : Plane) (hmeet : (S ∩ vacantComponent E q).Nonempty) :
    S ⊆ vacantComponent E q ∧
      ∀ x ∈ S, connectedComponentIn (vacantComponent E q ∩ Metric.ball p r) x = S := by
  obtain ⟨y, hyS, hyC⟩ := hmeet
  have hSC : S ⊆ vacantComponent E q := by
    have hSy : S ⊆ connectedComponentIn E.vacant y :=
      hconn.isPreconnected.subset_connectedComponentIn hyS (hsub.trans inter_subset_left)
    have heq : connectedComponentIn E.vacant q = connectedComponentIn E.vacant y :=
      connectedComponentIn_eq hyC
    change S ⊆ connectedComponentIn E.vacant q
    rw [heq]
    exact hSy
  refine ⟨hSC, ?_⟩
  intro x hx
  apply Subset.antisymm
  · calc
      connectedComponentIn (vacantComponent E q ∩ Metric.ball p r) x ⊆
          connectedComponentIn (E.vacant ∩ Metric.ball p r) x :=
        connectedComponentIn_mono x (inter_subset_inter_left _ (vacantComponent_subset E q))
      _ = S := hlocal x hx
  · exact hconn.isPreconnected.subset_connectedComponentIn hx
      (fun _ hz => ⟨hSC hz, (hsub hz).2⟩)

namespace MirrorEnvironment

/-- The two actual half-disks are exactly the local connected components.
A side belongs to a specified global component only when it meets it. -/
theorem exists_local_sides
    (E : Q32Legacy.MirrorEnvironment) [Finite E.Index] (i : E.Index) (p : Q32Legacy.Plane)
    (hp : p ∈ (E.mirror i).relativeInterior)
    (hother : ∀ j : E.Index, j ≠ i → p ∉ (E.mirror j).carrier) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : Q32Legacy.OrientedRigidMotion,
      g.apply 0 = p ∧
      g.apply '' {z : ℂ | z.im = 0} = (E.mirror i).supportingLine ∧
      E.vacant ∩ Metric.ball p r = g.apply '' Q32Legacy.lineDisk r ∧
      Disjoint (g.apply '' Q32Legacy.upperHalfDisk r) (g.apply '' Q32Legacy.lowerHalfDisk r) ∧
      (g.apply '' Q32Legacy.upperHalfDisk r) ∪ (g.apply '' Q32Legacy.lowerHalfDisk r) =
        E.vacant ∩ Metric.ball p r ∧
      ∀ S : Set Q32Legacy.Plane,
        (S = g.apply '' Q32Legacy.upperHalfDisk r ∨ S = g.apply '' Q32Legacy.lowerHalfDisk r) →
        S.Nonempty ∧ IsConnected S ∧ S ⊆ E.vacant ∩ Metric.ball p r ∧
        (∀ x ∈ S, connectedComponentIn (E.vacant ∩ Metric.ball p r) x = S) ∧
        (∀ q : Q32Legacy.Plane, (S ∩ Q32Legacy.vacantComponent E q).Nonempty →
          S ⊆ Q32Legacy.vacantComponent E q ∧
          ∀ x ∈ S,
            connectedComponentIn (Q32Legacy.vacantComponent E q ∩ Metric.ball p r) x = S) := by
  obtain ⟨r, hr, hmirror⟩ := E.exists_ball_mirrors_eq_supportingLine i p hp hother
  have hpc : p ∈ (E.mirror i).carrier := by
    rw [foundationSegment_carrier_eq]
    exact Or.inr hp
  have hpl : p ∈ (E.mirror i).supportingLine :=
    subset_affineSpan ℝ (E.mirror i).carrier hpc
  obtain ⟨g, hg0, hgline⟩ := (E.mirror i).exists_oriented_frame_at p hpl
  have hgball : g.apply '' Metric.ball (0 : ℂ) r = Metric.ball p r := by
    have h := g.toIsometryEquiv.image_ball (0 : ℂ) r
    change g.apply '' Metric.ball (0 : ℂ) r = Metric.ball (g.apply 0) r at h
    simpa only [hg0] using h
  have hvac : E.vacant ∩ Metric.ball p r =
      Metric.ball p r \ (E.mirror i).supportingLine := by
    ext x
    have hm := Set.ext_iff.mp hmirror x
    simp only [Set.mem_inter_iff] at hm
    simp only [MirrorEnvironment.vacant, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_sdiff]
    tauto
  have hvac_image : E.vacant ∩ Metric.ball p r = g.apply '' lineDisk r := by
    rw [lineDisk, Set.image_sdiff g.isometry.injective, hgball, hgline]
    exact hvac
  have hparts : upperHalfDisk r ∪ lowerHalfDisk r = lineDisk r := by
    ext z
    simp only [upperHalfDisk, lowerHalfDisk, lineDisk, Set.mem_union,
      Set.mem_inter_iff, Set.mem_sdiff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hb, hi⟩ | ⟨hb, hi⟩)
      · exact ⟨hb, ne_of_gt hi⟩
      · exact ⟨hb, ne_of_lt hi⟩
    · rintro ⟨hb, hi⟩
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact Or.inr ⟨hb, hi⟩
      · exact Or.inl ⟨hb, hi⟩
  have hdisj : Disjoint (g.apply '' upperHalfDisk r) (g.apply '' lowerHalfDisk r) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    have hab : a = b := g.isometry.injective (hax.trans hbx.symm)
    subst b
    have hau : 0 < a.im := ha.2
    have hal : a.im < 0 := hb.2
    exact (not_lt_of_ge (le_of_lt hau)) hal
  have hcover : (g.apply '' upperHalfDisk r) ∪ (g.apply '' lowerHalfDisk r) =
      E.vacant ∩ Metric.ball p r := by
    rw [← Set.image_union, hparts, ← hvac_image]
  have hupper_conn : IsConnected (g.apply '' upperHalfDisk r) :=
    (upperHalfDisk_isConnected r hr).image g.apply g.isometry.continuous.continuousOn
  have hlower_conn : IsConnected (g.apply '' lowerHalfDisk r) :=
    (lowerHalfDisk_isConnected r hr).image g.apply g.isometry.continuous.continuousOn
  have hupper_sub : g.apply '' upperHalfDisk r ⊆ E.vacant ∩ Metric.ball p r := by
    rw [← hcover]
    exact Set.subset_union_left
  have hlower_sub : g.apply '' lowerHalfDisk r ⊆ E.vacant ∩ Metric.ball p r := by
    rw [← hcover]
    exact Set.subset_union_right
  have hupper_cc : ∀ x ∈ g.apply '' upperHalfDisk r,
      connectedComponentIn (E.vacant ∩ Metric.ball p r) x = g.apply '' upperHalfDisk r := by
    rintro x ⟨z, hz, rfl⟩
    rw [hvac_image]
    exact connectedComponentIn_rigid_lineDisk_upper g r hr z hz
  have hlower_cc : ∀ x ∈ g.apply '' lowerHalfDisk r,
      connectedComponentIn (E.vacant ∩ Metric.ball p r) x = g.apply '' lowerHalfDisk r := by
    rintro x ⟨z, hz, rfl⟩
    rw [hvac_image]
    exact connectedComponentIn_rigid_lineDisk_lower g r hr z hz
  refine ⟨r, hr, g, hg0, hgline, hvac_image, hdisj, hcover, ?_⟩
  intro S hS
  rcases hS with hS | hS
  · subst S
    exact ⟨hupper_conn.nonempty, hupper_conn, hupper_sub, hupper_cc,
      side_in_vacantComponent E p r _ hupper_conn hupper_sub hupper_cc⟩
  · subst S
    exact ⟨hlower_conn.nonempty, hlower_conn, hlower_sub, hlower_cc,
      side_in_vacantComponent E p r _ hlower_conn hlower_sub hlower_cc⟩

end MirrorEnvironment

#print axioms Q32Legacy.Segment.exists_oriented_frame_at
#print axioms Q32Legacy.side_in_vacantComponent
#print axioms Q32Legacy.MirrorEnvironment.exists_local_sides

end Q32Legacy
