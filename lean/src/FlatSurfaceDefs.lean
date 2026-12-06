import Defs
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Genuine flat-surface, direction-bundle and geodesic-flow interfaces

Implements the parent-approved interface proposal, sections 3–6 (C03).
Geometric data and flow hypotheses are explicit; none of the analytic target
conclusions is a structure field. Compact supports live in the COMPLETED surface.
The oriented atlas / quotient direction core is selectively adapted from the
user-authorized read-only reference ../lean/src. Exact ranges and SHA256 hashes
are recorded in streams/analysis/outbox/reuse-manifest.json. No old module
imports, cone metric proof chain, canonical measure proof chain, or old
unfinished analytic proof package is inherited. This file contains no sorry.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal

namespace Q32
namespace FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Regular points in the completed metric surface. -/
abbrev RegularPart (X : Type*) (sing : Finset X) := {x : X // x ∉ sing}

/-- Probability-normalized angular measure, not the unnormalized circle volume. -/
abbrev angleHaar : Measure Direction :=
  AddCircle.haarAddCircle (T := 2 * Real.pi)

/-- Unit vector in a genuine oriented direction modulo `2π`. -/
def directionVector (θ : Direction) : Plane := (θ.toCircle : ℂ)

@[simp] theorem norm_directionVector (θ : Direction) : ‖directionVector θ‖ = 1 :=
  Circle.norm_coe _

/-- The local unit-speed straight flow, retaining the angular coordinate. -/
def straightStep (t : ℝ) (z : Plane × Direction) : Plane × Direction :=
  (z.1 + t • directionVector z.2, z.2)

@[simp] theorem straightStep_zero (z : Plane × Direction) : straightStep 0 z = z := by
  simp [straightStep]

/-- Time addition for the actual local Euclidean formula. -/
theorem straightStep_add (s t : ℝ) (z : Plane × Direction) :
    straightStep (s + t) z = straightStep s (straightStep t z) := by
  simp only [straightStep, add_smul, Prod.mk.injEq, and_true]
  abel

/-- Essential support over a compact set in the COMPLETED surface `X`.
No exclusion of the cone points from the compact set is imposed. -/
def BaseCompactSupport {X P : Type*} [TopologicalSpace X] [MeasurableSpace P]
    (ν : Measure P) (base : P → X) (f : P → ℂ) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ᵐ z ∂ν, base z ∉ K → f z = 0

/-- Genuine local angular Fourier integral, in the chosen flat coordinate.
It is total as a Bochner integral; integrability is a separate proof obligation. -/
def localFourierCoeff (F : Plane × Direction → ℂ) (j : ℤ) (x : Plane) : ℂ :=
  fourierCoeff (fun θ : Direction => F (x, θ)) j

/-- Weak derivative on an OPEN flat chart, with tests supported inside it.
This is not the weak derivative of an unjustified zero extension across its boundary. -/
def HasWeakDerivOn (U : Set Plane) (v : Plane) (f g : Plane → ℂ) : Prop :=
  LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn g U volume ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z in U, ((fderiv ℝ φ z) v) • f z) = -(∫ z in U, φ z • g z)

/-- Parallelism in the distributional sense: both REAL coordinate derivatives vanish.
Equivalently both Wirtinger derivatives vanish; this does not assert the function is zero. -/
def WeaklyParallelOn (U : Set Plane) (f : Plane → ℂ) : Prop :=
  HasWeakDerivOn U 1 f 0 ∧ HasWeakDerivOn U Complex.I f 0

/-! Selectively adapted from ../lean/src/FoundationFlatAtlas.lean:13–195. -/
section AtlasCore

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

end AtlasCore

/-! Selectively adapted from ../lean/src/FoundationFlatCocycle.lean:9–260. -/
section CocycleCore

 theorem OrientedRigidMotion.eq_of_eqOn_nonempty_open
    (g h : OrientedRigidMotion) {U : Set Plane}
    (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn g.apply h.apply U) :
    g = h := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyx⟩ := (preperfect_iff_nhds.mp hU.preperfect) x hx U (hU.mem_nhds hx)
  have h₁ := heq hx
  have h₂ := heq hy.1
  change (g.rotation : ℂ) * x + g.translation = (h.rotation : ℂ) * x + h.translation at h₁
  change (g.rotation : ℂ) * y + g.translation = (h.rotation : ℂ) * y + h.translation at h₂
  have hp : ((g.rotation : ℂ) - (h.rotation : ℂ)) * (y - x) = 0 := by
    linear_combination h₂ - h₁
  have hr : (g.rotation : ℂ) = (h.rotation : ℂ) := by
    have := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hyx)
    exact sub_eq_zero.mp this
  have hc : g.rotation = h.rotation := Subtype.ext hr
  have ha : g.angle = h.angle := by
    have hh := congrArg (fun z : Circle => (Complex.arg (z : ℂ) : Real.Angle)) hc
    simpa [OrientedRigidMotion.rotation] using hh
  have ht : g.translation = h.translation := by
    rw [hr] at h₁
    exact add_left_cancel h₁
  cases g
  cases h
  simp_all

private theorem exists_local_motion {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) :
    ∃ a : OrientedRigidMotion, ∃ U : Set Plane, IsOpen U ∧ x.1 ∈ U ∧ U ⊆ s ∧
      Set.EqOn f a.apply U := by
  obtain ⟨U, hU, hxU, hUs, a, ha⟩ := hf x x.2
  exact ⟨a, U, hU, hxU, hUs, ha⟩

noncomputable def flatLocalMotion {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) : OrientedRigidMotion :=
  Classical.choose (exists_local_motion hf x)

theorem flatLocalMotion_spec {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) :
    ∃ U : Set Plane, IsOpen U ∧ x.1 ∈ U ∧ U ⊆ s ∧
      Set.EqOn f (flatLocalMotion hf x).apply U :=
  Classical.choose_spec (exists_local_motion hf x)

theorem flatLocalMotion_eq_of_local {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) (x : s) (a : OrientedRigidMotion)
    {U : Set Plane} (hU : IsOpen U) (hxU : x.1 ∈ U)
    (ha : Set.EqOn f a.apply U) : flatLocalMotion hf x = a := by
  obtain ⟨V, hV, hxV, hVs, hv⟩ := flatLocalMotion_spec hf x
  apply OrientedRigidMotion.eq_of_eqOn_nonempty_open _ _ (hV.inter hU) ⟨x, hxV, hxU⟩
  intro y hy
  exact (hv hy.1).symm.trans (ha hy.2)

theorem flatLocalMotion_isLocallyConstant {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) : IsLocallyConstant (flatLocalMotion hf) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨U, hU, hxU, hUs, ha⟩ := flatLocalMotion_spec hf x
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hxU, ?_⟩
  intro y hy
  exact flatLocalMotion_eq_of_local hf y _ hU hy ha

theorem flatLocalAngle_isLocallyConstant {f : Plane → Plane} {s : Set Plane}
    (hf : LocallyOrientedRigid f s) :
    IsLocallyConstant (fun x : s => (flatLocalMotion hf x).angle) :=
  (flatLocalMotion_isLocallyConstant hf).comp OrientedRigidMotion.angle

theorem flatLocalMotion_comp {f g : Plane → Plane} {s t : Set Plane}
    (hf : LocallyOrientedRigid f s) (hg : LocallyOrientedRigid g t)
    (x : s) (hxt : f x.1 ∈ t) :
    flatLocalMotion (hf.comp hg) ⟨x.1, x.2, hxt⟩ =
      (flatLocalMotion hg ⟨f x.1, hxt⟩).comp (flatLocalMotion hf x) := by
  obtain ⟨U, hU, hxU, hUs, ha⟩ := flatLocalMotion_spec hf x
  obtain ⟨V, hV, hxV, hVt, hb⟩ := flatLocalMotion_spec hg ⟨f x.1, hxt⟩
  apply flatLocalMotion_eq_of_local _ _ _ (hU.inter (hV.preimage (flatLocalMotion hf x).isometry.continuous))
  · exact ⟨hxU, by simpa [← ha hxU] using hxV⟩
  · intro y hy
    change g (f y) = _
    rw [ha hy.1, hb hy.2, OrientedRigidMotion.comp_apply]

theorem flatLocalMotion_inverse {e : OpenPartialHomeomorph Plane Plane}
    (he : LocallyOrientedRigid e e.source) (x : e.source) :
    flatLocalMotion he.inverse ⟨e x.1, e.map_source x.2⟩ =
      (flatLocalMotion he x).symm := by
  obtain ⟨U, hU, hxU, hUs, ha⟩ := flatLocalMotion_spec he x
  apply flatLocalMotion_eq_of_local _ _ _ (e.isOpen_image_of_subset_source hU hUs)
  · exact ⟨x, hxU, rfl⟩
  · rintro z ⟨y, hy, rfl⟩
    rw [e.left_inv (hUs hy), ha hy, OrientedRigidMotion.symm_apply_apply]

/-- A point in the common chart source really determines a source point of the transition. -/
theorem flatChartTransition_mem_source {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (ei ej : OpenPartialHomeomorph M Plane) (p : M)
    (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    ei p ∈ (ei.symm.trans ej).source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨ei.map_source hpi, by simpa [ei.left_inv hpi] using hpj⟩

/-- The parameters are selected from an actual local representation of the chart transition. -/
noncomputable def flatChartMotion {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) : OrientedRigidMotion :=
  flatLocalMotion (orientedFlatAtlas_transition_locallyRigid h hei hej)
    ⟨ei p, flatChartTransition_mem_source ei ej p hpi hpj⟩

theorem flatChartMotion_spec {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    ∃ U : Set Plane, IsOpen U ∧ ei p ∈ U ∧ U ⊆ (ei.symm.trans ej).source ∧
      Set.EqOn (ei.symm.trans ej) (flatChartMotion h hei hej p hpi hpj).apply U :=
  flatLocalMotion_spec (orientedFlatAtlas_transition_locallyRigid h hei hej)
    ⟨ei p, flatChartTransition_mem_source ei ej p hpi hpj⟩

theorem flatChartMotion_apply {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    (flatChartMotion h hei hej p hpi hpj).apply (ei p) = ej p := by
  obtain ⟨U, hU, hpU, hUs, ha⟩ := flatChartMotion_spec h hei hej p hpi hpj
  simpa [OpenPartialHomeomorph.trans_apply, ei.left_inv hpi] using (ha hpU).symm

theorem flatChartMotion_isLocallyConstant {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) :
    IsLocallyConstant (fun p : ↥(ei.source ∩ ej.source) =>
      flatChartMotion h hei hej p.1 p.2.1 p.2.2) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨U, hU, hpU, hUs, ha⟩ := flatChartMotion_spec h hei hej p p.2.1 p.2.2
  refine ⟨Subtype.val ⁻¹' (ei.source ∩ ei ⁻¹' U),
    (ei.isOpen_inter_preimage hU).preimage continuous_subtype_val, ⟨p.2.1, hpU⟩, ?_⟩
  intro q hq
  exact flatLocalMotion_eq_of_local _ _ _ hU hq.2 ha

theorem flatChartAngle_isLocallyConstant {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) :
    IsLocallyConstant (fun p : ↥(ei.source ∩ ej.source) =>
      (flatChartMotion h hei hej p.1 p.2.1 p.2.2).angle) :=
  (flatChartMotion_isLocallyConstant h hei hej).comp OrientedRigidMotion.angle

/-- The partial coordinate transitions compose on their genuine common source;
    the direct transition is also defined there. -/
theorem flatChartTransition_comp_on_common {M : Type*} [TopologicalSpace M]
    (ei ej ek : OpenPartialHomeomorph M Plane) {z : Plane}
    (hij : z ∈ (ei.symm.trans ej).source)
    (hjk : (ei.symm.trans ej) z ∈ (ej.symm.trans ek).source) :
    z ∈ (ei.symm.trans ek).source ∧
      (ei.symm.trans ek) z = (ej.symm.trans ek) ((ei.symm.trans ej) z) := by
  have hi : z ∈ ei.symm.source := by
    rw [OpenPartialHomeomorph.trans_source] at hij
    exact hij.1
  have hj : ei.symm z ∈ ej.source := by
    rw [OpenPartialHomeomorph.trans_source] at hij
    exact hij.2
  have hk : ei.symm z ∈ ek.source := by
    rw [OpenPartialHomeomorph.trans_source] at hjk
    have h := hjk.2
    change ej.symm (ej (ei.symm z)) ∈ ek.source at h
    simpa [ej.left_inv hj] using h
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hi, hk⟩
  · change ek (ei.symm z) = ek (ej.symm (ej (ei.symm z)))
    rw [ej.left_inv hj]

theorem flatChartMotion_cocycle {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej ek : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) (hek : ek ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) (hpk : p ∈ ek.source) :
    flatChartMotion h hei hek p hpi hpk =
      (flatChartMotion h hej hek p hpj hpk).comp (flatChartMotion h hei hej p hpi hpj) := by
  obtain ⟨U, hU, hpU, hUs, ha⟩ := flatChartMotion_spec h hei hej p hpi hpj
  obtain ⟨V, hV, hpV, hVs, hb⟩ := flatChartMotion_spec h hej hek p hpj hpk
  apply flatLocalMotion_eq_of_local _ _ _
    (hU.inter (hV.preimage (flatChartMotion h hei hej p hpi hpj).isometry.continuous))
  · refine ⟨hpU, ?_⟩
    simpa [flatChartMotion_apply h hei hej p hpi hpj] using hpV
  · intro z hz
    have hjk : (ei.symm.trans ej) z ∈ (ej.symm.trans ek).source := by
      rw [ha hz.1]
      exact hVs hz.2
    have hcomp := flatChartTransition_comp_on_common ei ej ek (hUs hz.1) hjk
    calc
      (ei.symm.trans ek) z = (ej.symm.trans ek) ((ei.symm.trans ej) z) := hcomp.2
      _ = (flatChartMotion h hej hek p hpj hpk).apply
            ((flatChartMotion h hei hej p hpi hpj).apply z) := by
        rw [ha hz.1, hb hz.2]
      _ = ((flatChartMotion h hej hek p hpj hpk).comp
            (flatChartMotion h hei hej p hpi hpj)).apply z := by
        rw [OrientedRigidMotion.comp_apply]

theorem flatChartMotion_inverse {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    (h : OrientedFlatAtlas M) {ei ej : OpenPartialHomeomorph M Plane}
    (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M)
    (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) :
    flatChartMotion h hej hei p hpj hpi = (flatChartMotion h hei hej p hpi hpj).symm := by
  have hv := flatLocalMotion_inverse (orientedFlatAtlas_transition_locallyRigid h hei hej)
    ⟨ei p, flatChartTransition_mem_source ei ej p hpi hpj⟩
  simpa [flatChartMotion, OpenPartialHomeomorph.trans_apply, ei.left_inv hpi] using hv

section ChartParameterLaws
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable (h : OrientedFlatAtlas M) {ei ej ek : OpenPartialHomeomorph M Plane}
variable (hei : ei ∈ atlas Plane M) (hej : ej ∈ atlas Plane M) (hek : ek ∈ atlas Plane M)
variable (p : M) (hpi : p ∈ ei.source) (hpj : p ∈ ej.source) (hpk : p ∈ ek.source)

theorem flatChartAngle_cocycle :
    (flatChartMotion h hei hek p hpi hpk).angle =
      (flatChartMotion h hej hek p hpj hpk).angle +
        (flatChartMotion h hei hej p hpi hpj).angle := by
  have h' := congrArg OrientedRigidMotion.angle (flatChartMotion_cocycle h hei hej hek p hpi hpj hpk)
  simpa [OrientedRigidMotion.comp] using h'

theorem flatChartRotation_cocycle :
    (flatChartMotion h hei hek p hpi hpk).rotation =
      (flatChartMotion h hej hek p hpj hpk).rotation *
        (flatChartMotion h hei hej p hpi hpj).rotation := by
  have h' := congrArg OrientedRigidMotion.rotation (flatChartMotion_cocycle h hei hej hek p hpi hpj hpk)
  simpa [OrientedRigidMotion.comp, OrientedRigidMotion.rotation] using h'

theorem flatChartTranslation_cocycle :
    (flatChartMotion h hei hek p hpi hpk).translation =
      ((flatChartMotion h hej hek p hpj hpk).rotation : ℂ) *
        (flatChartMotion h hei hej p hpi hpj).translation +
          (flatChartMotion h hej hek p hpj hpk).translation := by
  exact congrArg OrientedRigidMotion.translation (flatChartMotion_cocycle h hei hej hek p hpi hpj hpk)

omit hek hpk in
theorem flatChartAngle_inverse :
    (flatChartMotion h hej hei p hpj hpi).angle =
      -(flatChartMotion h hei hej p hpi hpj).angle := by
  exact congrArg OrientedRigidMotion.angle (flatChartMotion_inverse h hei hej p hpi hpj)

omit hek hpk in
theorem flatChartRotation_inverse :
    (flatChartMotion h hej hei p hpj hpi).rotation =
      (flatChartMotion h hei hej p hpi hpj).rotation⁻¹ := by
  have h' := congrArg OrientedRigidMotion.rotation (flatChartMotion_inverse h hei hej p hpi hpj)
  simpa [OrientedRigidMotion.symm, OrientedRigidMotion.rotation] using h'

omit hek hpk in
theorem flatChartTranslation_inverse :
    (flatChartMotion h hej hei p hpj hpi).translation =
      -(((flatChartMotion h hei hej p hpi hpj).rotation⁻¹ : Circle) : ℂ) *
        (flatChartMotion h hei hej p hpi hpj).translation := by
  have h' := congrArg OrientedRigidMotion.translation (flatChartMotion_inverse h hei hej p hpi hpj)
  simpa [OrientedRigidMotion.symm, OrientedRigidMotion.rotation] using h'
end ChartParameterLaws

end CocycleCore

/-! Selectively adapted from ../lean/src/FoundationDirectionBundle.lean:10–205. -/
section DirectionCore

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- The self transition is the identity, by local uniqueness of rigid motions. -/
theorem flatChartMotion_self (h : OrientedFlatAtlas M)
    {e : OpenPartialHomeomorph M Plane} (he : e ∈ atlas Plane M)
    (p : M) (hp : p ∈ e.source) :
    flatChartMotion h he he p hp hp = OrientedRigidMotion.one := by
  unfold flatChartMotion
  apply flatLocalMotion_eq_of_local _ _ _ e.open_target (e.map_source hp)
  intro z hz
  change e (e.symm z) = OrientedRigidMotion.one.apply z
  rw [e.right_inv hz, OrientedRigidMotion.one_apply]

/-- An actual member of the manifold's unique atlas. -/
def DirectionChart (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] :=
  {e : OpenPartialHomeomorph M Plane // e ∈ atlas Plane M}

/-- A genuine local chart, point in its source, and oriented angle. -/
structure DirectionRepresentative (M : Type*) [TopologicalSpace M]
    [ChartedSpace Plane M] where
  chart : DirectionChart M
  point : M
  mem_source : point ∈ chart.val.source
  angle : Real.Angle

/-- At a common base point, angles differ by the actual local chart motion. -/
def directionRel (h : OrientedFlatAtlas M)
    (u v : DirectionRepresentative M) : Prop :=
  ∃ hp : u.point = v.point,
    v.angle = u.angle +
      (flatChartMotion h u.chart.property v.chart.property
        u.point u.mem_source (hp.symm ▸ v.mem_source)).angle

theorem directionRel_refl (h : OrientedFlatAtlas M) (u : DirectionRepresentative M) :
    directionRel h u u := by
  refine ⟨rfl, ?_⟩
  simp [flatChartMotion_self, OrientedRigidMotion.one]

theorem directionRel_symm (h : OrientedFlatAtlas M) {u v : DirectionRepresentative M}
    (huv : directionRel h u v) : directionRel h v u := by
  rcases u with ⟨i, p, hi, a⟩
  rcases v with ⟨j, q, hj, b⟩
  rcases huv with ⟨hp, ha⟩
  cases hp
  refine ⟨rfl, ?_⟩
  dsimp at ha ⊢
  rw [flatChartAngle_inverse h i.property j.property p hi hj]
  rw [ha]
  abel

theorem directionRel_trans (h : OrientedFlatAtlas M) {u v w : DirectionRepresentative M}
    (huv : directionRel h u v) (hvw : directionRel h v w) : directionRel h u w := by
  rcases u with ⟨i, p, hi, a⟩
  rcases v with ⟨j, q, hj, b⟩
  rcases w with ⟨k, r, hk, c⟩
  rcases huv with ⟨hp, ha⟩
  rcases hvw with ⟨hq, hb⟩
  cases hp
  cases hq
  refine ⟨rfl, ?_⟩
  dsimp at ha hb ⊢
  rw [flatChartAngle_cocycle h i.property j.property k.property p hi hj hk]
  rw [hb, ha]
  abel

/-- The equivalence relation is proved from self, inverse, and cocycle. -/
def directionSetoid (h : OrientedFlatAtlas M) : Setoid (DirectionRepresentative M) where
  r := directionRel h
  iseqv := ⟨directionRel_refl h, fun huv => directionRel_symm h huv,
    fun huv hvw => directionRel_trans h huv hvw⟩

/-- The actual quotient of local directions, not a globally trivial product. -/
def DirectionBundle (h : OrientedFlatAtlas M) := Quotient (directionSetoid h)

/-- Descend the common base point to the quotient. -/
def directionProj (h : OrientedFlatAtlas M) : DirectionBundle h → M :=
  Quotient.lift (fun u => u.point) (fun _ _ huv => huv.choose)

/-- The quotient class of a local direction. -/
def directionMk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) : DirectionBundle h :=
  Quotient.mk (directionSetoid h) ⟨e, p, hp, θ⟩

@[simp] theorem directionProj_mk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) :
    directionProj h (directionMk h e p hp θ) = p := rfl

/-- Equality of arbitrary quotient constructors is exactly the actual transition relation. -/
theorem directionRepresentative_mk_eq_iff (h : OrientedFlatAtlas M)
    (u v : DirectionRepresentative M) :
    (Quotient.mk (directionSetoid h) u : DirectionBundle h) =
      Quotient.mk (directionSetoid h) v ↔ directionRel h u v := by
  constructor
  · exact Quotient.exact
  · intro huv
    apply Quotient.sound
    exact huv

theorem directionMk_eq_iff (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (p q : M)
    (hpi : p ∈ ei.val.source) (hqj : q ∈ ej.val.source) (a b : Real.Angle) :
    directionMk h ei p hpi a = directionMk h ej q hqj b ↔
      directionRel h ⟨ei, p, hpi, a⟩ ⟨ej, q, hqj, b⟩ :=
  directionRepresentative_mk_eq_iff h _ _

/-- The explicit inverse of the local chart: create a class in the given chart. -/
def directionLocalMk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (x : e.val.source × Real.Angle) :
    {q : DirectionBundle h // directionProj h q ∈ e.val.source} :=
  ⟨directionMk h e x.1 x.1.property x.2, by simpa using x.1.property⟩

theorem directionLocalMk_injective (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Function.Injective (directionLocalMk h e) := by
  rintro ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, b⟩ heq
  have hr : directionRel h ⟨e, p, hp, a⟩ ⟨e, q, hq, b⟩ :=
    Quotient.exact (congrArg Subtype.val heq)
  rcases hr with ⟨hpq, ha⟩
  cases hpq
  dsimp at ha
  simp [flatChartMotion_self, OrientedRigidMotion.one] at ha
  cases ha
  rfl

theorem directionLocalMk_surjective (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Function.Surjective (directionLocalMk h e) := by
  rintro ⟨q, hq⟩
  refine Quotient.inductionOn q ?_ hq
  intro u hp
  have hp' : u.point ∈ e.val.source := hp
  refine ⟨(⟨u.point, hp'⟩, u.angle +
    (flatChartMotion h u.chart.property e.property u.point u.mem_source hp').angle), ?_⟩
  apply Subtype.ext
  apply Eq.symm
  apply Quotient.sound
  exact ⟨rfl, rfl⟩

/-- Genuine set-theoretic local equivalence; its inverse is `directionLocalMk`. -/
def directionLocalEquiv (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    {q : DirectionBundle h // directionProj h q ∈ e.val.source} ≃
      (e.val.source × Real.Angle) :=
  (Equiv.ofBijective (directionLocalMk h e)
    ⟨directionLocalMk_injective h e, directionLocalMk_surjective h e⟩).symm

@[simp] theorem directionLocalEquiv_symm_apply (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (x : e.val.source × Real.Angle) :
    (directionLocalEquiv h e).symm x = directionLocalMk h e x := rfl

theorem directionLocalEquiv_base (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (q : {q : DirectionBundle h // directionProj h q ∈ e.val.source}) :
    ((directionLocalEquiv h e q).1 : M) = directionProj h q.1 := by
  have heq := (directionLocalEquiv h e).symm_apply_apply q
  have hb := congrArg (fun z : {q : DirectionBundle h // directionProj h q ∈ e.val.source} =>
    directionProj h z.1) heq
  change ((directionLocalEquiv h e q).1 : M) = directionProj h q.1 at hb
  exact hb

@[simp] theorem directionLocalEquiv_mk (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) :
    directionLocalEquiv h e ⟨directionMk h e p hp θ, by simpa using hp⟩ =
      (⟨p, hp⟩, θ) := by
  exact (directionLocalEquiv h e).apply_symm_apply (⟨p, hp⟩, θ)

/-- Coordinates of any local representative in any chart containing its point. -/
theorem directionLocalEquiv_mk_change (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (p : M) (hpi : p ∈ ei.val.source)
    (hpj : p ∈ ej.val.source) (θ : Real.Angle) :
    (directionLocalEquiv h ej ⟨directionMk h ei p hpi θ, by simpa using hpj⟩).2 =
      θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle := by
  have heq : directionMk h ei p hpi θ =
      directionMk h ej p hpj (θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle) := by
    apply Quotient.sound
    exact ⟨rfl, rfl⟩
  have hs : (⟨directionMk h ei p hpi θ, by simpa using hpj⟩ :
      {q : DirectionBundle h // directionProj h q ∈ ej.val.source}) =
      ⟨directionMk h ej p hpj (θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle),
        by simpa using hpj⟩ := Subtype.ext heq
  rw [hs, directionLocalEquiv_mk]

theorem directionLocalEquiv_overlap (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (q : DirectionBundle h)
    (hqi : directionProj h q ∈ ei.val.source) (hqj : directionProj h q ∈ ej.val.source) :
    (directionLocalEquiv h ej ⟨q, hqj⟩).2 =
      (directionLocalEquiv h ei ⟨q, hqi⟩).2 +
        (flatChartMotion h ei.property ej.property (directionProj h q) hqi hqj).angle := by
  refine Quotient.inductionOn q ?_ hqi hqj
  intro u hi hj
  rcases u with ⟨ek, p, hp, θ⟩
  change p ∈ ei.val.source at hi
  change p ∈ ej.val.source at hj
  change (directionLocalEquiv h ej ⟨directionMk h ek p hp θ, by simpa using hj⟩).2 =
      (directionLocalEquiv h ei ⟨directionMk h ek p hp θ, by simpa using hi⟩).2 +
        (flatChartMotion h ei.property ej.property p hi hj).angle
  rw [directionLocalEquiv_mk_change h ek ej p hp hj θ,
    directionLocalEquiv_mk_change h ek ei p hp hi θ]
  rw [flatChartAngle_cocycle h ek.property ei.property ej.property p hp hi hj]
  abel

end DirectionCore

/-! Selectively adapted from ../lean/src/FoundationDirectionTopology.lean:11–182. -/
section DirectionTopologyCore

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

abbrev DirectionChartParameters (M : Type*) [TopologicalSpace M]
    [ChartedSpace Plane M] :=
  Σ e : DirectionChart M, e.val.source × Real.Angle

def directionParameterMap (h : OrientedFlatAtlas M) :
    DirectionChartParameters M → DirectionBundle h :=
  fun v => directionMk h v.1 v.2.1 v.2.1.property v.2.2

instance directionBundleTopology (h : OrientedFlatAtlas M) :
    TopologicalSpace (DirectionBundle h) :=
  TopologicalSpace.coinduced (directionParameterMap h) inferInstance

def directionChartMap (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (x : e.val.source × Real.Angle) : DirectionBundle h :=
  directionMk h e x.1 x.1.property x.2

theorem directionParameterMap_surjective (h : OrientedFlatAtlas M) :
    Function.Surjective (directionParameterMap h) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro u
  exact ⟨⟨u.chart, ⟨⟨u.point, u.mem_source⟩, u.angle⟩⟩, rfl⟩

theorem directionParameterMap_isQuotientMap (h : OrientedFlatAtlas M) :
    Topology.IsQuotientMap (directionParameterMap h) :=
  ⟨⟨rfl⟩, directionParameterMap_surjective h⟩

theorem directionBundle_isOpen_iff (h : OrientedFlatAtlas M)
    (U : Set (DirectionBundle h)) :
    IsOpen U ↔ ∀ e : DirectionChart M, IsOpen ((directionChartMap h e) ⁻¹' U) := by
  change @IsOpen _ (TopologicalSpace.coinduced (directionParameterMap h) inferInstance) U ↔ _
  rw [isOpen_coinduced, isOpen_sigma_iff]
  rfl

theorem directionChartMap_continuous (h : OrientedFlatAtlas M)
    (e : DirectionChart M) : Continuous (directionChartMap h e) := by
  exact continuous_def.mpr (fun U hU => (directionBundle_isOpen_iff h U).mp hU e)

theorem directionProj_continuous (h : OrientedFlatAtlas M) :
    Continuous (directionProj h) := by
  change @Continuous _ _ (TopologicalSpace.coinduced (directionParameterMap h) inferInstance) _ (directionProj h)
  apply continuous_coinduced_dom.mpr
  apply continuous_sigma
  intro e
  exact continuous_subtype_val.comp continuous_fst

theorem isOpen_directionProj_source (h : OrientedFlatAtlas M)
    (e : DirectionChart M) :
    IsOpen {q : DirectionBundle h | directionProj h q ∈ e.val.source} :=
  e.val.open_source.preimage (directionProj_continuous h)

/-- Parameters in chart `i` whose base also lies in chart `j`. -/
abbrev DirectionChartOverlap (i j : DirectionChart M) :=
  {x : i.val.source × Real.Angle // (x.1 : M) ∈ j.val.source}

/-- The actual coordinate transition, with the locally chosen chart angle. -/
def directionOverlapMap (h : OrientedFlatAtlas M) (i j : DirectionChart M)
    (x : DirectionChartOverlap i j) : j.val.source × Real.Angle :=
  (⟨x.1.1, x.2⟩,
    x.1.2 + (flatChartMotion h i.property j.property x.1.1 x.1.1.property x.2).angle)

theorem directionOverlapMap_continuous (h : OrientedFlatAtlas M)
    (i j : DirectionChart M) : Continuous (directionOverlapMap h i j) := by
  have hp : Continuous (fun x : DirectionChartOverlap i j => (x.1.1 : M)) :=
    (continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val
  have hi : Continuous (fun x : DirectionChartOverlap i j =>
      (⟨(x.1.1 : M), x.1.1.property, x.2⟩ : ↥(i.val.source ∩ j.val.source))) :=
    hp.subtype_mk _
  have ha := (flatChartAngle_isLocallyConstant h i.property j.property).continuous.comp hi
  exact (hp.subtype_mk _).prodMk ((continuous_snd.comp continuous_subtype_val).add ha)

theorem directionChartMap_overlap (h : OrientedFlatAtlas M)
    (i j : DirectionChart M) (x : DirectionChartOverlap i j) :
    directionChartMap h i x.1 = directionChartMap h j (directionOverlapMap h i j x) := by
  apply Quotient.sound
  exact ⟨rfl, rfl⟩

/-- Every chart map is open; the proof uses the genuine continuous overlap transitions. -/
theorem directionChartMap_isOpenMap (h : OrientedFlatAtlas M)
    (i : DirectionChart M) : IsOpenMap (directionChartMap h i) := by
  intro V hV
  apply (directionBundle_isOpen_iff h _).mpr
  intro j
  let D : Set (j.val.source × Real.Angle) := {x | (x.1 : M) ∈ i.val.source}
  have hD : IsOpen D := i.val.open_source.preimage (continuous_subtype_val.comp continuous_fst)
  have hO : IsOpen ((directionOverlapMap h j i) ⁻¹' V) :=
    hV.preimage (directionOverlapMap_continuous h j i)
  have hImage : IsOpen (Subtype.val '' ((directionOverlapMap h j i) ⁻¹' V)) :=
    hD.isOpenMap_subtype_val _ hO
  convert hImage using 1
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    have hp : (y.1 : M) = (x.1 : M) := by
      have hh := congrArg (directionProj h) heq
      simpa [directionChartMap] using hh
    have hx : (x.1 : M) ∈ i.val.source := hp ▸ y.1.property
    let z : DirectionChartOverlap j i := ⟨x, hx⟩
    have he : directionOverlapMap h j i z = y := by
      apply directionLocalMk_injective h i
      apply Subtype.ext
      exact (directionChartMap_overlap h j i z).symm.trans heq.symm
    exact ⟨z, by simpa [he] using hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨directionOverlapMap h j i z, hz, (directionChartMap_overlap h j i z).symm⟩

theorem directionLocalEquiv_continuous (h : OrientedFlatAtlas M)
    (e : DirectionChart M) : Continuous (directionLocalEquiv h e) := by
  apply continuous_def.mpr
  intro V hV
  have hopen := (directionChartMap_isOpenMap h e) V hV
  have heq : (directionLocalEquiv h e) ⁻¹' V =
      Subtype.val ⁻¹' (directionChartMap h e '' V) := by
    ext q
    constructor
    · intro hq
      refine ⟨directionLocalEquiv h e q, hq, ?_⟩
      exact congrArg Subtype.val ((directionLocalEquiv h e).symm_apply_apply q)
    · rintro ⟨x, hx, hxq⟩
      have hh : directionLocalMk h e x = q := Subtype.ext hxq
      change directionLocalEquiv h e q ∈ V
      rw [← hh, ← directionLocalEquiv_symm_apply, Equiv.apply_symm_apply]
      exact hx
  rw [heq]
  exact hopen.preimage continuous_subtype_val

theorem directionLocalMk_continuous (h : OrientedFlatAtlas M)
    (e : DirectionChart M) : Continuous (directionLocalMk h e) := by
  exact (directionChartMap_continuous h e).subtype_mk _

/-- The original set equivalence, now proved to be a homeomorphism. -/
def directionLocalHomeomorph (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    {q : DirectionBundle h // directionProj h q ∈ e.val.source} ≃ₜ
      (e.val.source × Real.Angle) where
  toEquiv := directionLocalEquiv h e
  continuous_toFun := directionLocalEquiv_continuous h e
  continuous_invFun := directionLocalMk_continuous h e

theorem directionLocalHomeomorph_toEquiv (h : OrientedFlatAtlas M)
    (e : DirectionChart M) :
    (directionLocalHomeomorph h e).toEquiv = directionLocalEquiv h e := rfl

@[simp] theorem directionLocalHomeomorph_apply (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (q : {q : DirectionBundle h // directionProj h q ∈ e.val.source}) :
    directionLocalHomeomorph h e q = directionLocalEquiv h e q := rfl

@[simp] theorem directionLocalHomeomorph_symm_apply (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (x : e.val.source × Real.Angle) :
    (directionLocalHomeomorph h e).symm x = directionLocalMk h e x := rfl

@[simp] theorem directionLocalHomeomorph_mk (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) :
    directionLocalHomeomorph h e ⟨directionMk h e p hp θ, by simpa using hp⟩ =
      (⟨p, hp⟩, θ) :=
  directionLocalEquiv_mk h e p hp θ

theorem directionLocalHomeomorph_mk_change (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (p : M) (hpi : p ∈ ei.val.source)
    (hpj : p ∈ ej.val.source) (θ : Real.Angle) :
    (directionLocalHomeomorph h ej ⟨directionMk h ei p hpi θ, by simpa using hpj⟩).2 =
      θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle :=
  directionLocalEquiv_mk_change h ei ej p hpi hpj θ

theorem directionLocalHomeomorph_overlap (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (q : DirectionBundle h)
    (hqi : directionProj h q ∈ ei.val.source) (hqj : directionProj h q ∈ ej.val.source) :
    (directionLocalHomeomorph h ej ⟨q, hqj⟩).2 =
      (directionLocalHomeomorph h ei ⟨q, hqi⟩).2 +
        (flatChartMotion h ei.property ej.property (directionProj h q) hqi hqj).angle :=
  directionLocalEquiv_overlap h ei ej q hqi hqj

end DirectionTopologyCore

/-! Selectively adapted from ../lean/src/FoundationDirectionBorel.lean:11–87. -/
section DirectionBorelCore

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- The Borel sigma algebra of the existing direction-bundle topology. -/
instance directionBundleMeasurableSpace (h : OrientedFlatAtlas M) :
    MeasurableSpace (DirectionBundle h) := borel (DirectionBundle h)

instance directionBundleBorelSpace (h : OrientedFlatAtlas M) :
    BorelSpace (DirectionBundle h) := ⟨rfl⟩

/-- A countable subfamily of the actual atlas covers the base and its full preimage. -/
theorem direction_countable_chart_cover [SecondCountableTopology M]
    (h : OrientedFlatAtlas M) :
    ∃ C : Set (DirectionChart M), C.Countable ∧
      (⋃ e ∈ C, e.val.source) = Set.univ ∧
      (⋃ e ∈ C, {q : DirectionBundle h | directionProj h q ∈ e.val.source}) = Set.univ := by
  have hcover : (Set.univ : Set M) ⊆ ⋃ e : DirectionChart M, e.val.source := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨chartAt Plane x, chart_mem_atlas Plane x⟩,
      mem_chart_source Plane x⟩
  obtain ⟨C, hC, hcov⟩ := (isLindelof_univ : IsLindelof (Set.univ : Set M)).elim_countable_subcover
    (fun e : DirectionChart M => e.val.source) (fun e => e.val.open_source) hcover
  refine ⟨C, hC, Set.eq_univ_iff_forall.mpr (fun x => hcov (Set.mem_univ x)), ?_⟩
  apply Set.eq_univ_iff_forall.mpr
  intro q
  simpa only [Set.mem_iUnion, Set.mem_setOf_eq] using hcov (Set.mem_univ (directionProj h q))

-- Angular measurable/Borel instances are the shared ones in current Defs.

section Measurable
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The existing subtype and product measurable spaces are the product topology's Borel space. -/
theorem directionChartProduct_borelSpace (e : DirectionChart M) :
    BorelSpace (e.val.source × Real.Angle) := by
  infer_instance

/-- The inherited measurable space of the local bundle domain is Borel. -/
theorem directionChartDomain_borelSpace (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    BorelSpace {q : DirectionBundle h // directionProj h q ∈ e.val.source} := by
  infer_instance

/-- The actual projection is measurable for the original Borel structures. -/
theorem directionProj_measurable (h : OrientedFlatAtlas M) : Measurable (directionProj h) :=
  (directionProj_continuous h).measurable

/-- The previously constructed local homeomorphism is measurable. -/
theorem directionLocalHomeomorph_measurable (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Measurable (directionLocalHomeomorph h e) := by
  letI := directionChartProduct_borelSpace e
  letI := directionChartDomain_borelSpace h e
  exact (directionLocalHomeomorph h e).continuous_toFun.measurable

/-- Its inverse is measurable for the same existing subtype/product structures. -/
theorem directionLocalHomeomorph_symm_measurable
    (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Measurable (directionLocalHomeomorph h e).symm := by
  letI := directionChartProduct_borelSpace e
  letI := directionChartDomain_borelSpace h e
  exact (directionLocalHomeomorph h e).continuous_invFun.measurable

/-- The measurable equivalence with the identical underlying set equivalence. -/
def directionLocalMeasurableEquiv (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    {q : DirectionBundle h // directionProj h q ∈ e.val.source} ≃ᵐ
      (e.val.source × Real.Angle) where
  toEquiv := directionLocalEquiv h e
  measurable_toFun := directionLocalHomeomorph_measurable h e
  measurable_invFun := directionLocalHomeomorph_symm_measurable h e

theorem directionLocalMeasurableEquiv_toEquiv
    (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    (directionLocalMeasurableEquiv h e).toEquiv = directionLocalEquiv h e := rfl

end Measurable

end DirectionBorelCore

/-! Selectively adapted from ../lean/src/FoundationConeRaw.lean:16–68. -/
section RawConeCore

/-- Equal radii, with the angular coordinate forgotten exactly at radius zero. -/
def coneRawSetoid (a : ℝ) : Setoid (ℝ≥0 × AddCircle a) where
  r p q := p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2)
  iseqv := ⟨
    fun p => ⟨rfl, Or.inr rfl⟩,
    fun {p q} h => ⟨h.1.symm, h.2.elim (fun hp => Or.inl (h.1.symm.trans hp))
      (fun hp => Or.inr hp.symm)⟩,
    fun {p q t} h h' => ⟨h.1.trans h'.1,
      h.2.elim (fun hp => Or.inl hp) (fun hp =>
        h'.2.elim (fun hq => Or.inl (h.1.trans hq)) (fun hq => Or.inr (hp.trans hq)))⟩⟩

/-- The zero-radius circle collapsed to a single point. -/
def ConeRaw (a : ℝ) := Quotient (coneRawSetoid a)

def coneRawMk (a : ℝ) (r : ℝ≥0) (θ : AddCircle a) : ConeRaw a :=
  Quotient.mk (coneRawSetoid a) (r, θ)

def coneRawRadius {a : ℝ} : ConeRaw a → ℝ≥0 :=
  Quotient.lift Prod.fst (fun _ _ h => h.1)

def coneRawVertex (a : ℝ) : ConeRaw a := coneRawMk a 0 0

/-- The prescribed law-of-cosines expression on representatives. -/
def coneRawPairDist {a : ℝ} (p q : ℝ≥0 × AddCircle a) : ℝ :=
  Real.sqrt ((p.1 : ℝ)^2 + (q.1 : ℝ)^2 -
    2 * (p.1 : ℝ) * (q.1 : ℝ) * Real.cos (min Real.pi (dist p.2 q.2)))

theorem coneRawPairDist_congr_left {a : ℝ} (p p' q : ℝ≥0 × AddCircle a)
    (h : (coneRawSetoid a).r p p') : coneRawPairDist p q = coneRawPairDist p' q := by
  rcases p with ⟨r, θ⟩
  rcases p' with ⟨r', θ'⟩
  rcases q with ⟨s, φ⟩
  change r = r' ∧ (r = 0 ∨ θ = θ') at h
  rcases h with ⟨rfl, h | h⟩
  · simp [coneRawPairDist, h]
  · subst θ'
    rfl

theorem coneRawPairDist_congr_right {a : ℝ} (p q q' : ℝ≥0 × AddCircle a)
    (h : (coneRawSetoid a).r q q') : coneRawPairDist p q = coneRawPairDist p q' := by
  rcases p with ⟨r, θ⟩
  rcases q with ⟨s, φ⟩
  rcases q' with ⟨s', φ'⟩
  change s = s' ∧ (s = 0 ∨ φ = φ') at h
  rcases h with ⟨rfl, h | h⟩
  · simp [coneRawPairDist, h]
  · subst φ'
    rfl

/-- The candidate distance is a genuine two-variable quotient lift. -/
def coneRawDist {a : ℝ} : ConeRaw a → ConeRaw a → ℝ :=
  Quotient.lift₂ coneRawPairDist (fun p q p' q' hp hq =>
    (coneRawPairDist_congr_left p p' q hp).trans (coneRawPairDist_congr_right p' q q' hq))

end RawConeCore

/-! ## Metric cone balls, completed surfaces, genuine local product measures -/

/-- An actual ball is equivalent to the polar cone quotient with its exact distance.
No arbitrary metric or topology is installed on the model, and no triangle-inequality
proof package is needed to state this genuinely geometric local hypothesis. -/
structure ConeBall (X : Type*) [MetricSpace X]
    (sing : Finset X) (p : {x : X // x ∈ sing}) where
  angle : ℝ
  angle_pos : 0 < angle
  radius : ℝ
  radius_pos : 0 < radius
  model : ↥(Metric.ball p.val radius) ≃
    {q : ConeRaw angle // (coneRawRadius q : ℝ) < radius}
  center : (model ⟨p.val, Metric.mem_ball_self radius_pos⟩).val = coneRawVertex angle
  dist_eq : ∀ x y : Metric.ball p.val radius,
    dist (x : X) (y : X) = coneRawDist (model x).val (model y).val
  isolated : ∀ x ∈ Metric.ball p.val radius, x ∈ sing ↔ x = p.val

/-- Finitely many positive-numbered planar ends outside one compact completed core.
The end charts are locally, not globally, ambient-metric isometries. -/
structure PlaneEnds (X : Type*) [MetricSpace X] (sing : Finset X)
    [ChartedSpace Plane (RegularPart X sing)] where
  count : ℕ
  count_pos : 0 < count
  core : Set X
  core_compact : IsCompact core
  singular_in_core : ∀ p ∈ sing, p ∈ core
  chart : Fin count → OpenPartialHomeomorph (RegularPart X sing) Plane
  radius : Fin count → ℝ
  radius_pos : ∀ i, 0 < radius i
  target_eq : ∀ i, (chart i).target = {z : Plane | radius i < ‖z‖}
  source_disjoint : Pairwise (fun i j => Disjoint (chart i).source (chart j).source)
  source_cover : (⋃ i, (chart i).source) = {x : RegularPart X sing | x.val ∉ core}
  local_metric : ∀ i, ∀ x ∈ (chart i).source,
    ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧ U ⊆ (chart i).source ∧
      Isometry (fun y : U => chart i y)
  oriented : ∀ i, ∀ e ∈ atlas Plane (RegularPart X sing),
    LocallyOrientedRigid (e.symm.trans (chart i)) (e.symm.trans (chart i)).source

/-- The actual completed, connected, proper, oriented boundaryless Euclidean
cone surface. The regular subtype inherits its metric and Borel structure.
There is NO rigidity, Fourier, Sobolev, area bound, or flow conclusion in this data. -/
structure EuclideanConeSurface (X : Type*) [MetricSpace X] (sing : Finset X)
    [ChartedSpace Plane (RegularPart X sing)] where
  proper : ProperSpace X
  connected : ConnectedSpace X
  intrinsic : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : Path x y,
    eVariationOn (fun t : unitInterval => γ t) Set.univ ≤ edist x y + ENNReal.ofReal ε
  regularFlat : OrientedFlatAtlas (RegularPart X sing)
  regular_local_metric : ∀ e ∈ atlas Plane (RegularPart X sing), ∀ x ∈ e.source,
    ∃ U : Set (RegularPart X sing), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      Isometry (fun y : U => e y)
  cone : ∀ p : {x : X // x ∈ sing}, ConeBall X sing p
  ends : PlaneEnds X sing

section Measures

/-- These measures are specified by REAL flat charts and the REAL direction quotient.
The identities force Euclidean area and its normalized angular product locally.
Canonical measure gluing / existence is a separate geometric construction, not an axiom.
The BorelSpace binder is explicit, so it cannot be dropped as an unused section variable. -/
structure FlatMeasures {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    [MeasurableSpace S] [BorelSpace S] (h : OrientedFlatAtlas S) where
  area : Measure S
  liouville : Measure (DirectionBundle h)
  area_chart : ∀ e : DirectionChart S,
    area.restrict e.val.source =
      Measure.map e.val.symm ((volume : Measure Plane).restrict e.val.target)
  liouville_chart : ∀ e : DirectionChart S,
    liouville.restrict {q | directionProj h q ∈ e.val.source} =
      Measure.map (fun x : e.val.source × Real.Angle =>
        directionMk h e x.1 x.1.property x.2)
        ((area.comap (Subtype.val : e.val.source → S)).prod angleHaar)
end Measures

section SurfaceFlow
variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

/-- The genuine direction bundle of the regular part, not a globally chosen product. -/
abbrev RegularPhase (surface : EuclideanConeSurface X sing) :=
  DirectionBundle surface.regularFlat

/-- Projection into the COMPLETED surface, permitting compact supports to meet cones. -/
def phaseProj (surface : EuclideanConeSurface X sing) (z : RegularPhase surface) : X :=
  (directionProj surface.regularFlat z).val

/-- In every genuine chart, each good initial state moves for a nonzero time interval
by the unit-speed Euclidean straight line, retaining its local direction. -/
def LocallyStraight (surface : EuclideanConeSurface X sing)
    (G : Set (RegularPhase surface))
    (Φ : ℝ → RegularPhase surface → RegularPhase surface) : Prop :=
  ∀ e : DirectionChart (RegularPart X sing), ∀ p : RegularPart X sing,
    ∀ hp : p ∈ e.val.source, ∀ θ : Real.Angle,
    directionMk surface.regularFlat e p hp θ ∈ G →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ p' : RegularPart X sing, ∃ hp' : p' ∈ e.val.source,
        Φ t (directionMk surface.regularFlat e p hp θ) =
          directionMk surface.regularFlat e p' hp' θ ∧
        e.val p' = e.val p + t • directionVector θ

variable [MeasurableSpace X] [BorelSpace X]

/-- A true all-real-time geodesic flow on ONE invariant conull set. On its null
complement the maps are fixed by identity solely to obtain total measurable maps.
No strong continuity, generator/core theorem or analytic conclusion is assumed. -/
structure RegularGeodesicFlow (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) where
  good : Set (RegularPhase surface)
  good_measurable : MeasurableSet good
  good_conull : μ.liouville goodᶜ = 0
  map : ℝ → RegularPhase surface → RegularPhase surface
  measurable : Measurable (Function.uncurry map)
  zero : ∀ z, map 0 z = z
  add : ∀ s t z, map (s+t) z = map s (map t z)
  good_invariant : ∀ t z, z ∈ good ↔ map t z ∈ good
  bad_fixed : ∀ t z, z ∉ good → map t z = z
  preserving : ∀ t, MeasurePreserving (map t) μ.liouville μ.liouville
  local_straight : LocallyStraight surface good map

/-- Flow invariance as equality of a.e. representatives for each fixed real time.
For a MemLp-2 function this is exactly the L² Koopman invariance in Theorem 2.1. -/
def FlowInvariant {surface : EuclideanConeSurface X sing}
    {μ : FlatMeasures surface.regularFlat} (F : RegularGeodesicFlow surface μ)
    (f : RegularPhase surface → ℂ) : Prop :=
  ∀ t : ℝ, (fun z => f (F.map t z)) =ᵐ[μ.liouville] f
end SurfaceFlow

section ActualCoefficients
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]

/-- Pull back the actual ambient function into a true flat chart. Zero outside the
chart target makes this a total function, and DOES NOT impose boundary conditions. -/
def chartPull (h : OrientedFlatAtlas S) (f : DirectionBundle h → ℂ)
    (e : DirectionChart S) (w : Plane × Real.Angle) : ℂ := by
  classical
  exact if hw : w.1 ∈ e.val.target then
    f (directionMk h e (e.val.symm w.1) (e.val.map_target hw) w.2)
  else 0

/-- Actual normalized angular Fourier integral, not a freely supplied operator. -/
def chartCoeff (h : OrientedFlatAtlas S) (f : DirectionBundle h → ℂ)
    (e : DirectionChart S) (j : ℤ) : Plane → ℂ :=
  localFourierCoeff (chartPull h f e) j

/-- Every local coefficient has both real coordinate weak derivatives zero.
The tests lie INSIDE the chart target; this is not global weak parallelism of the
zero extension. The cocycle of coefficients is a theorem of the actual integrals. -/
def CoefficientsParallel (h : OrientedFlatAtlas S)
    (f : DirectionBundle h → ℂ) : Prop :=
  ∀ j : ℤ, ∀ e : DirectionChart S,
    WeaklyParallelOn e.val.target (chartCoeff h f e j)
example (h : OrientedFlatAtlas S) :
    directionBundleMeasurableSpace h = borel (DirectionBundle h) := rfl
end ActualCoefficients

/-- Elaboration checks share the direction Borel data installed by Defs. -/
example : Q32.directionMeasurableSpace =
    inferInstanceAs (MeasurableSpace (AddCircle (2 * Real.pi))) := rfl

example : angleHaar = AddCircle.haarAddCircle (T := 2 * Real.pi) := rfl

#check @FlatMeasures
#check @RegularGeodesicFlow
#print axioms norm_directionVector
#print axioms straightStep_add
#print axioms BaseCompactSupport
#print axioms HasWeakDerivOn
#print axioms orientedRigidGroupoid
#print axioms flatChartMotion_cocycle
#print axioms DirectionBundle
#print axioms directionLocalMeasurableEquiv
#print axioms coneRawDist
#print axioms ConeBall
#print axioms EuclideanConeSurface
#print axioms FlatMeasures
#print axioms RegularGeodesicFlow
#print axioms CoefficientsParallel
#print axioms FlowInvariant

end FlatSurface
end Q32
