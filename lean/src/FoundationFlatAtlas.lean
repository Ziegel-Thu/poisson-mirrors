import Mathlib.Geometry.Manifold.HasGroupoid
import MirrorDefs

/-! The oriented rigid-motion groupoid on the complex plane and compatible atlases.
The local condition is pointwise: different components may carry different motions.
Compatibility is only a statement about coordinate transitions, not a metric on M. -/

noncomputable section

open Set

namespace Q32Legacy

/-- A direct Euclidean motion: one oriented angle and one translation. -/
structure OrientedRigidMotion where
  angle : Real.Angle
  translation : Plane

namespace OrientedRigidMotion

def rotation (g : OrientedRigidMotion) : Circle := g.angle.toCircle

def apply (g : OrientedRigidMotion) (z : Plane) : Plane :=
  (g.rotation : ℂ) * z + g.translation

def one : OrientedRigidMotion := ⟨0, 0⟩

/-- `g.comp h` acts first by `h`, then by `g`. -/
def comp (g h : OrientedRigidMotion) : OrientedRigidMotion :=
  ⟨g.angle + h.angle, (g.rotation : ℂ) * h.translation + g.translation⟩

def symm (g : OrientedRigidMotion) : OrientedRigidMotion :=
  ⟨-g.angle, -(((-g.angle).toCircle : ℂ) * g.translation)⟩

@[simp] theorem one_apply (z : Plane) : one.apply z = z := by
  simp [one, apply, rotation]

@[simp] theorem comp_apply (g h : OrientedRigidMotion) (z : Plane) :
    (g.comp h).apply z = g.apply (h.apply z) := by
  simp [comp, apply, rotation, mul_add, mul_assoc, add_assoc]

@[simp] theorem symm_apply_apply (g : OrientedRigidMotion) (z : Plane) :
    g.symm.apply (g.apply z) = z := by
  simp [symm, apply, rotation, mul_add, Circle.coe_ne_zero]

@[simp] theorem apply_symm_apply (g : OrientedRigidMotion) (z : Plane) :
    g.apply (g.symm.apply z) = z := by
  simp [symm, apply, rotation, mul_add, Circle.coe_ne_zero]

theorem isometry (g : OrientedRigidMotion) : Isometry g.apply := by
  apply Isometry.of_dist_eq
  intro x y
  simp [apply, dist_eq_norm, ← mul_sub]

def toIsometryEquiv (g : OrientedRigidMotion) : Plane ≃ᵢ Plane where
  toFun := g.apply
  invFun := g.symm.apply
  left_inv := g.symm_apply_apply
  right_inv := g.apply_symm_apply
  isometry_toFun := g.isometry

end OrientedRigidMotion

/-- Each point in the domain has an open neighborhood where `f` agrees with
some oriented rigid motion. No common motion is imposed on different components. -/
def LocallyOrientedRigid (f : Plane → Plane) (s : Set Plane) : Prop :=
  ∀ x ∈ s, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧
    ∃ g : OrientedRigidMotion, Set.EqOn f g.apply U

namespace LocallyOrientedRigid

theorem id_univ : LocallyOrientedRigid id univ := by
  intro x hx
  exact ⟨univ, isOpen_univ, mem_univ x, subset_rfl, OrientedRigidMotion.one,
    fun y hy => (OrientedRigidMotion.one_apply y).symm⟩

theorem congr {f g : Plane → Plane} {s : Set Plane}
    (h : LocallyOrientedRigid f s) (heq : Set.EqOn g f s) :
    LocallyOrientedRigid g s := by
  intro x hx
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := h x hx
  exact ⟨U, hU, hxU, hUs, a, fun y hy => (heq (hUs hy)).trans (ha hy)⟩

theorem restrict {f : Plane → Plane} {s t : Set Plane}
    (h : LocallyOrientedRigid f s) (ht : IsOpen t) :
    LocallyOrientedRigid f (s ∩ t) := by
  intro x hx
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := h x hx.1
  refine ⟨U ∩ t, hU.inter ht, ⟨hxU, hx.2⟩, ?_, a, ?_⟩
  · exact inter_subset_inter_left t hUs
  · exact ha.mono inter_subset_left

theorem locality {f : Plane → Plane} {s : Set Plane}
    (h : ∀ x ∈ s, ∃ v, IsOpen v ∧ x ∈ v ∧ LocallyOrientedRigid f (s ∩ v)) :
    LocallyOrientedRigid f s := by
  intro x hx
  obtain ⟨v, hv, hxv, hfv⟩ := h x hx
  obtain ⟨U, hU, hxU, hUsub, a, ha⟩ := hfv x ⟨hx, hxv⟩
  exact ⟨U, hU, hxU, hUsub.trans inter_subset_left, a, ha⟩

theorem comp {f g : Plane → Plane} {s t : Set Plane}
    (hf : LocallyOrientedRigid f s) (hg : LocallyOrientedRigid g t) :
    LocallyOrientedRigid (g ∘ f) (s ∩ f ⁻¹' t) := by
  intro x hx
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := hf x hx.1
  obtain ⟨V, hV, hxV, hVt, b, hb⟩ := hg (f x) hx.2
  refine ⟨U ∩ a.apply ⁻¹' V, hU.inter (hV.preimage a.isometry.continuous),
    ⟨hxU, ?_⟩, ?_, b.comp a, ?_⟩
  · simpa [← ha hxU] using hxV
  · intro y hy
    refine ⟨hUs hy.1, ?_⟩
    apply hVt
    simpa [ha hy.1] using hy.2
  · intro y hy
    change g (f y) = (b.comp a).apply y
    rw [ha hy.1, hb hy.2, OrientedRigidMotion.comp_apply]

theorem locally_isometry {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) {x : Plane} (hx : x ∈ s) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧
      Isometry (fun y : U => f y) := by
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := hf x hx
  refine ⟨U, hU, hxU, hUs, ?_⟩
  apply Isometry.of_dist_eq
  intro y z
  rw [ha y.2, ha z.2]
  exact a.isometry.dist_eq y z

/-- A local rigid model of an open partial homeomorphism automatically gives
an inverse local rigid model, without imposing it as an extra assumption. -/
theorem inverse {e : OpenPartialHomeomorph Plane Plane}
    (he : LocallyOrientedRigid e e.source) : LocallyOrientedRigid e.symm e.target := by
  intro y hy
  have hx : e.symm y ∈ e.source := e.map_target hy
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := he (e.symm y) hx
  refine ⟨e '' U, e.isOpen_image_of_subset_source hU hUs, ?_, ?_, a.symm, ?_⟩
  · exact ⟨e.symm y, hxU, e.right_inv hy⟩
  · rintro z ⟨x, hxU', rfl⟩
    exact e.map_source (hUs hxU')
  · rintro z ⟨x, hxU', rfl⟩
    rw [e.left_inv (hUs hxU'), ha hxU', OrientedRigidMotion.symm_apply_apply]

end LocallyOrientedRigid

/-- Mathlib's pregroupoid mechanism closes the pointwise local property under
composition, local gluing, identity and equality on the source. -/
def orientedRigidPregroupoid : Pregroupoid Plane where
  property := LocallyOrientedRigid
  comp := fun hf hg _ _ _ => hf.comp hg
  id_mem := LocallyOrientedRigid.id_univ
  locality := fun _ h => LocallyOrientedRigid.locality h
  congr := fun _ heq h => h.congr heq

def orientedRigidGroupoid : StructureGroupoid Plane := orientedRigidPregroupoid.groupoid

theorem mem_orientedRigidGroupoid_iff (e : OpenPartialHomeomorph Plane Plane) :
    e ∈ orientedRigidGroupoid ↔ LocallyOrientedRigid e e.source := by
  rw [orientedRigidGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨And.left, fun h => ⟨h, h.inverse⟩⟩

/-- The resulting structure groupoid is stable under restriction to open sets. -/
instance orientedRigidGroupoid_closedUnderRestriction :
    ClosedUnderRestriction orientedRigidGroupoid where
  closedUnderRestriction := by
    intro e he s hs
    apply (mem_orientedRigidGroupoid_iff _).2
    have h := ((mem_orientedRigidGroupoid_iff e).1 he).restrict hs
    rw [e.restr_source' s hs]
    exact h

/-- The sole atlas compatibility predicate; it does not install a metric on `M`. -/
abbrev OrientedFlatAtlas (M : Type*) [TopologicalSpace M]
    [ChartedSpace Plane M] : Prop := HasGroupoid M orientedRigidGroupoid

theorem orientedFlatAtlas_transition {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {e e' : OpenPartialHomeomorph M Plane}
    (he : e ∈ atlas Plane M) (he' : e' ∈ atlas Plane M) :
    e.symm.trans e' ∈ orientedRigidGroupoid := h.compatible he he'

theorem orientedFlatAtlas_transition_locallyRigid {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    {e e' : OpenPartialHomeomorph M Plane}
    (he : e ∈ atlas Plane M) (he' : e' ∈ atlas Plane M) :
    LocallyOrientedRigid (e.symm.trans e') (e.symm.trans e').source :=
  (mem_orientedRigidGroupoid_iff _).mp (orientedFlatAtlas_transition h he he')

/-- Each transition is genuinely isometric on a suitable open neighborhood
of any point in its source; this does not assert a metric on the manifold. -/
theorem orientedFlatAtlas_transition_locally_isometry {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    {e e' : OpenPartialHomeomorph M Plane}
    (he : e ∈ atlas Plane M) (he' : e' ∈ atlas Plane M)
    {x : Plane} (hx : x ∈ (e.symm.trans e').source) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ U ⊆ (e.symm.trans e').source ∧
      Isometry (fun y : U => (e.symm.trans e') y) :=
  (orientedFlatAtlas_transition_locallyRigid h he he').locally_isometry hx

#print axioms Q32Legacy.OrientedRigidMotion.comp_apply
#print axioms Q32Legacy.OrientedRigidMotion.symm_apply_apply
#print axioms Q32Legacy.OrientedRigidMotion.apply_symm_apply
#print axioms Q32Legacy.OrientedRigidMotion.isometry
#print axioms Q32Legacy.OrientedRigidMotion.toIsometryEquiv
#print axioms Q32Legacy.LocallyOrientedRigid.comp
#print axioms Q32Legacy.LocallyOrientedRigid.locally_isometry
#print axioms Q32Legacy.LocallyOrientedRigid.inverse
#print axioms Q32Legacy.orientedRigidPregroupoid
#print axioms Q32Legacy.orientedRigidGroupoid
#print axioms Q32Legacy.mem_orientedRigidGroupoid_iff
#print axioms Q32Legacy.orientedRigidGroupoid_closedUnderRestriction
#print axioms Q32Legacy.orientedFlatAtlas_transition
#print axioms Q32Legacy.orientedFlatAtlas_transition_locallyRigid
#print axioms Q32Legacy.orientedFlatAtlas_transition_locally_isometry

end Q32Legacy
