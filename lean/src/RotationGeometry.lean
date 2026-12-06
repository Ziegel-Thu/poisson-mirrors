import Mathlib.Analysis.Complex.Isometry
import BilliardMeasurable
import BilliardBridge

/-! Actual marked rotations. The direction quotient is the existing canonical
`Billiard.directionInclination`, not a chosen representative. Adapted formulas
from the authorized read-only ProbabilityMarkedRigidIntensity.lean. -/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Q32.RotationGeometry

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The genuine linear isometric rotation of the Euclidean plane. -/
def planeRotation (γ : Direction) : Plane ≃ₗᵢ[ℝ] Plane :=
  _root_.rotation γ.toCircle

/-- Simultaneous center rotation and unoriented mark rotation. -/
def markedRotation (γ : Direction) (p : PoissonModel.Marked) : PoissonModel.Marked :=
  (Billiard.velocity γ * p.1, p.2 + Billiard.directionInclination γ)

@[simp] theorem planeRotation_apply (γ : Direction) (x : Plane) :
    planeRotation γ x = Billiard.velocity γ * x := rfl

theorem continuous_directionInclination : Continuous Billiard.directionInclination := by
  apply continuous_coinduced_dom.mpr
  exact AddCircle.continuous_mk' Real.pi

@[simp] theorem directionInclination_add (α γ : Direction) :
    Billiard.directionInclination (α + γ) =
      Billiard.directionInclination α + Billiard.directionInclination γ := by
  induction α using Real.Angle.induction_on with | _ a =>
  induction γ using Real.Angle.induction_on with | _ b =>
  simp only [← Real.Angle.coe_add, Billiard.directionInclination_coe, AddCircle.coe_add]

@[simp] theorem directionInclination_zero : Billiard.directionInclination 0 = 0 := by
  simpa using Billiard.directionInclination_coe 0

@[simp] theorem velocity_add (α γ : Direction) :
    Billiard.velocity (α + γ) = Billiard.velocity α * Billiard.velocity γ := by
  simp [Billiard.velocity]

@[simp] theorem markedRotation_zero (p : PoissonModel.Marked) : markedRotation 0 p = p := by
  cases p
  simp [markedRotation, Billiard.velocity]

theorem markedRotation_add (α γ : Direction) (p : PoissonModel.Marked) :
    markedRotation (α + γ) p = markedRotation α (markedRotation γ p) := by
  simp [markedRotation, mul_assoc, add_comm, add_left_comm]

theorem measurable_markedRotation (γ : Direction) : Measurable (markedRotation γ) := by
  exact (measurable_const.mul measurable_fst).prodMk (measurable_snd.add measurable_const)

/-- Rotation of a counting configuration; no transformation of Raw is asserted. -/
def configurationRotation (γ : Direction)
    (ξ : Measure PoissonModel.Marked) : Measure PoissonModel.Marked :=
  Measure.map (markedRotation γ) ξ

theorem measurable_configurationRotation (γ : Direction) :
    Measurable (configurationRotation γ) :=
  Measure.measurable_map _ (measurable_markedRotation γ)


@[simp] theorem velocity_coe (θ : ℝ) :
    Billiard.velocity (θ : Direction) = unitDirection θ := by
  simp only [Billiard.velocity, Real.Angle.coe_toCircle,
    Real.Angle.cos_coe, Real.Angle.sin_coe, unitDirection]

private theorem unitDirection_add (a b : ℝ) :
    unitDirection (a + b) = unitDirection a * unitDirection b := by
  rw [← velocity_coe, Real.Angle.coe_add, velocity_add, velocity_coe, velocity_coe]

/-- The whole closed segment is rotated, with its actual length unchanged. -/
def rotateSegment (γ : Direction) (s : Segment) : Segment where
  center := planeRotation γ s.center
  inclination := s.inclination + Billiard.directionInclination γ
  length := s.length
  length_pos := s.length_pos

theorem carrier_rotateSegment (γ : Direction) (s : Segment) :
    (rotateSegment γ s).carrier = planeRotation γ '' s.carrier := by
  induction γ using Real.Angle.induction_on with | _ φ =>
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hmark : ((θ + φ : ℝ) : Inclination) =
      (rotateSegment (φ : Direction) s).inclination := by
    simp [rotateSegment, hθ]
  rw [(rotateSegment (φ : Direction) s).carrier_of_angle (θ + φ) hmark,
    s.carrier_of_angle θ hθ]
  have h := image_segment ℝ
    (planeRotation (φ : Direction)).toLinearEquiv.toLinearMap.toAffineMap
    (endpointMinusAt s.center s.length θ) (endpointPlusAt s.center s.length θ)
  simpa [carrierAt, rotateSegment, endpointMinusAt, endpointPlusAt,
    planeRotation_apply, unitDirection_add, mul_smul_comm, mul_comm,
    mul_add, mul_sub, mul_assoc, mul_left_comm, Set.image_pair] using h.symm

theorem endpoints_rotateSegment (γ : Direction) (s : Segment) :
    (rotateSegment γ s).endpoints = planeRotation γ '' s.endpoints := by
  induction γ using Real.Angle.induction_on with | _ φ =>
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hmark : ((θ + φ : ℝ) : Inclination) =
      (rotateSegment (φ : Direction) s).inclination := by
    simp [rotateSegment, hθ]
  rw [(rotateSegment (φ : Direction) s).endpoints_of_angle (θ + φ) hmark,
    s.endpoints_of_angle θ hθ]
  simp [endpointsAt, rotateSegment, endpointMinusAt, endpointPlusAt,
    planeRotation_apply, unitDirection_add, mul_smul_comm, mul_comm,
    mul_add, mul_sub, mul_assoc, mul_left_comm, Set.image_pair]

theorem relativeInterior_rotateSegment (γ : Direction) (s : Segment) :
    (rotateSegment γ s).relativeInterior = planeRotation γ '' s.relativeInterior := by
  induction γ using Real.Angle.induction_on with | _ φ =>
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective s.inclination
  have hmark : ((θ + φ : ℝ) : Inclination) =
      (rotateSegment (φ : Direction) s).inclination := by
    simp [rotateSegment, hθ]
  rw [(rotateSegment (φ : Direction) s).relativeInterior_of_angle (θ + φ) hmark,
    s.relativeInterior_of_angle θ hθ]
  have h := image_openSegment ℝ
    (planeRotation (φ : Direction)).toLinearEquiv.toLinearMap.toAffineMap
    (endpointMinusAt s.center s.length θ) (endpointPlusAt s.center s.length θ)
  simpa [interiorAt, rotateSegment, endpointMinusAt, endpointPlusAt,
    planeRotation_apply, unitDirection_add, mul_smul_comm, mul_comm,
    mul_add, mul_sub, mul_assoc, mul_left_comm, Set.image_pair] using h.symm

/-- Geometric matching of the actual mirrors, retaining multiplicities. It says
nothing about dynamics or probabilities. Different valid enumerations are allowed. -/
structure MirrorRotation (E F : MirrorEnvironment) (γ : Direction) where
  indexEquiv : E.Index ≃ F.Index
  mirror_eq : ∀ i, F.mirror (indexEquiv i) = rotateSegment γ (E.mirror i)

def rotatePhase (γ : Direction) (z : Phase) : Phase :=
  (planeRotation γ z.1, z.2 + γ)

theorem ray_rotate (γ : Direction) (z : Phase) (t : ℝ) :
    Billiard.ray (rotatePhase γ z) t = planeRotation γ (Billiard.ray z t) := by
  simp [Billiard.ray, rotatePhase, planeRotation_apply, velocity_add,
    mul_add, mul_smul_comm, mul_comm, mul_assoc, mul_left_comm]

theorem MirrorRotation.mirrors (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) : F.mirrors = planeRotation γ '' E.mirrors := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i, rfl⟩ := h.indexEquiv.surjective j
    rw [h.mirror_eq i, carrier_rotateSegment] at hj
    obtain ⟨y, hy, rfl⟩ := hj
    exact ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    apply Set.mem_iUnion.mpr
    refine ⟨h.indexEquiv i, ?_⟩
    rw [h.mirror_eq i, carrier_rotateSegment]
    exact Set.mem_image_of_mem _ hi

theorem MirrorRotation.vacant (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) (x : Plane) :
    planeRotation γ x ∈ F.vacant ↔ x ∈ E.vacant := by
  change planeRotation γ x ∉ F.mirrors ↔ x ∉ E.mirrors
  rw [h.mirrors E F γ]
  exact not_congr (planeRotation γ).injective.mem_set_image

theorem freeFrom_rotate (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) (z : Phase) :
    Billiard.FreeFrom F (rotatePhase γ z) ↔ Billiard.FreeFrom E z := by
  unfold Billiard.FreeFrom
  simp only [ray_rotate, h.mirrors E F γ, (planeRotation γ).injective.mem_set_image]

private theorem doubleInclination_add (ϕ ψ : Inclination) :
    Billiard.doubleInclination (ϕ + ψ) =
      Billiard.doubleInclination ϕ + Billiard.doubleInclination ψ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective ϕ
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  rw [← AddCircle.coe_add, Billiard.doubleInclination_coe,
    Billiard.doubleInclination_coe, Billiard.doubleInclination_coe,
    ← Real.Angle.coe_add]
  congr 1
  ring

private theorem doubleInclination_direction (γ : Direction) :
    Billiard.doubleInclination (Billiard.directionInclination γ) = γ + γ := by
  induction γ using Real.Angle.induction_on with | _ a =>
  simp only [Billiard.directionInclination_coe, Billiard.doubleInclination_coe,
    ← Real.Angle.coe_add]
  congr 1
  ring

private theorem reflect_rotate (ϕ : Inclination) (α γ : Direction) :
    Billiard.reflect (ϕ + Billiard.directionInclination γ) (α + γ) =
      Billiard.reflect ϕ α + γ := by
  simp only [Billiard.reflect, doubleInclination_add, doubleInclination_direction]
  abel

/-- A single ordinary first-contact reflection rotates with unchanged positive
flight time. Endpoints, multiple contacts and tangencies may NOT count as steps. -/
theorem flightStep_rotate (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) (p q : Phase) (τ : ℝ) (i : E.Index)
    (hi : Billiard.FlightStep E p q τ i) :
    Billiard.FlightStep F (rotatePhase γ p) (rotatePhase γ q) τ (h.indexEquiv i) := by
  obtain ⟨hfirst, hord, rfl⟩ := hi
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Billiard.FirstContact, ray_rotate, h.mirrors E F γ,
      (planeRotation γ).injective.mem_set_image] using hfirst
  · obtain ⟨hinterior, hunique, hnon⟩ := hord
    refine ⟨?_, ?_, ?_⟩
    · rw [ray_rotate, h.mirror_eq i, relativeInterior_rotateSegment]
      exact Set.mem_image_of_mem _ hinterior
    · intro j hj
      obtain ⟨k, rfl⟩ := h.indexEquiv.surjective j
      have hki : k ≠ i := fun heq => hj (congrArg h.indexEquiv heq)
      rw [ray_rotate, h.mirror_eq k, carrier_rotateSegment,
        (planeRotation γ).injective.mem_set_image]
      exact hunique k hki
    · simp only [rotatePhase, h.mirror_eq i, rotateSegment, Billiard.NonTangent,
        directionInclination_add] at *
      exact fun heq => hnon (add_right_cancel heq)
  · rw [ray_rotate]
    simp [rotatePhase, h.mirror_eq i, rotateSegment, reflect_rotate]

/-- Physical covariance, retaining both a genuinely free terminal ray and
infinitely many ordinary legs with full clock coverage. -/
theorem globalTrace_rotate (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) (z : Phase) (X : ℝ≥0 → Plane)
    (hX : Billiard.GlobalTrace E z X) :
    Billiard.GlobalTrace F (rotatePhase γ z) (fun t => planeRotation γ (X t)) := by
  obtain ⟨hv, q, T, hq, hT, hlegs⟩ := hX
  refine ⟨(h.vacant E F γ z.1).mpr hv, (fun n => rotatePhase γ (q n)), T,
    congrArg (rotatePhase γ) hq, hT, ?_⟩
  rcases hlegs with hfinite | hinfinite
  · obtain ⟨N, hstep, hfree, hsegment, htail⟩ := hfinite
    left
    refine ⟨N, ?_, (freeFrom_rotate E F γ h _).mpr hfree, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, hi⟩ := hstep n hn
      exact ⟨h.indexEquiv i, flightStep_rotate E F γ h _ _ _ i hi⟩
    · intro n hn t ht ht'
      change planeRotation γ (X t) =
        Billiard.ray (rotatePhase γ (q n)) ((t : ℝ) - (T n : ℝ))
      rw [hsegment n hn t ht ht', ray_rotate]
    · intro t ht
      change planeRotation γ (X t) =
        Billiard.ray (rotatePhase γ (q N)) ((t : ℝ) - (T N : ℝ))
      rw [htail t ht, ray_rotate]
  · obtain ⟨hstep, hcover, hsegment⟩ := hinfinite
    right
    refine ⟨?_, hcover, ?_⟩
    · intro n
      obtain ⟨i, hi⟩ := hstep n
      exact ⟨h.indexEquiv i, flightStep_rotate E F γ h _ _ _ i hi⟩
    · intro n t ht ht'
      change planeRotation γ (X t) =
        Billiard.ray (rotatePhase γ (q n)) ((t : ℝ) - (T n : ℝ))
      rw [hsegment n t ht ht', ray_rotate]

@[simp] theorem directionInclination_neg (γ : Direction) :
    Billiard.directionInclination (-γ) = -Billiard.directionInclination γ := by
  induction γ using Real.Angle.induction_on with | _ a =>
  simp only [← Real.Angle.coe_neg, Billiard.directionInclination_coe, AddCircle.coe_neg]

@[simp] theorem planeRotation_zero (x : Plane) : planeRotation 0 x = x := by
  simp [planeRotation_apply, Billiard.velocity]

theorem planeRotation_add (α γ : Direction) (x : Plane) :
    planeRotation (α + γ) x = planeRotation α (planeRotation γ x) := by
  simp [planeRotation_apply, velocity_add, mul_assoc]

@[simp] theorem planeRotation_neg_apply (γ : Direction) (x : Plane) :
    planeRotation (-γ) (planeRotation γ x) = x := by
  rw [← planeRotation_add, neg_add_cancel, planeRotation_zero]

@[simp] theorem rotatePhase_neg_apply (γ : Direction) (z : Phase) :
    rotatePhase (-γ) (rotatePhase γ z) = z := by
  rcases z with ⟨x, α⟩
  change (planeRotation (-γ) (planeRotation γ x), (α + γ) + -γ) = (x, α)
  rw [planeRotation_neg_apply, add_neg_cancel_right]

@[simp] theorem rotateSegment_zero (s : Segment) : rotateSegment 0 s = s := by
  cases s
  simp [rotateSegment, Billiard.velocity]

theorem rotateSegment_add (α γ : Direction) (s : Segment) :
    rotateSegment (α + γ) s = rotateSegment α (rotateSegment γ s) := by
  cases s
  simp [rotateSegment, mul_assoc, add_comm, add_left_comm]

/-- The geometric matching has a genuine inverse, not just forward trajectory
covariance. This will transport failure of regularity as well as success. -/
def MirrorRotation.symm {E F : MirrorEnvironment} {γ : Direction}
    (h : MirrorRotation E F γ) : MirrorRotation F E (-γ) where
  indexEquiv := h.indexEquiv.symm
  mirror_eq := by
    intro j
    have hj := h.mirror_eq (h.indexEquiv.symm j)
    simp only [Equiv.apply_symm_apply] at hj
    rw [hj, ← rotateSegment_add, neg_add_cancel, rotateSegment_zero]

theorem MirrorRotation.vacant_set (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) : F.vacant = planeRotation γ '' E.vacant := by
  ext y
  obtain ⟨x, rfl⟩ := (planeRotation γ).surjective y
  exact (h.vacant E F γ x).trans (planeRotation γ).injective.mem_set_image.symm

/-- Actual connected components, not a proxy graph or an abstract event field. -/
theorem MirrorRotation.component (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) (x : Plane) :
    vacantComponent F (planeRotation γ x) = planeRotation γ '' vacantComponent E x := by
  by_cases hx : x ∈ E.vacant
  · rw [vacantComponent, vacantComponent, h.vacant_set E F γ]
    exact ((planeRotation γ).toHomeomorph.image_connectedComponentIn hx).symm
  · rw [vacantComponent_eq_empty hx,
      vacantComponent_eq_empty (mt (h.vacant E F γ x).mp hx), Set.image_empty]

/-- Topological unbounded-vacancy covariance includes both vacancy and genuine
component boundedness, so it is valid also at points lying on mirrors. -/
theorem unbounded_rotate (E F : MirrorEnvironment) (γ : Direction)
    (h : MirrorRotation E F γ) (x : Plane) :
    InUnboundedComponent F (planeRotation γ x) ↔ InUnboundedComponent E x := by
  unfold InUnboundedComponent
  rw [h.vacant E F γ, h.component E F γ]
  apply and_congr_right
  intro _
  apply not_congr
  rw [Metric.isBounded_image_iff, Metric.isBounded_iff]
  simp only [(planeRotation γ).isometry.dist_eq]

/-- The rotation-specific instantiation of a shared active-slot transport
contract. This consumes concrete point/mark data; it assumes no dynamics. -/
def mirrorRotation_of_slot_transport (ε : ℝ) (hε : 0 < ε)
    (ω ω' : PoissonModel.Raw) (γ : Direction)
    (e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω')
    (hp : ∀ s, PoissonModel.point ω' (e s).val =
      planeRotation γ (PoissonModel.point ω s.val))
    (hm : ∀ s, PoissonModel.mark ω' (e s).val =
      PoissonModel.mark ω s.val + Billiard.directionInclination γ) :
    MirrorRotation (RandomBilliard.environment ε hε ω)
      (RandomBilliard.environment ε hε ω') γ where
  indexEquiv := e
  mirror_eq := by
    intro s
    change PoissonModel.segment ε hε ω' (e s) =
      rotateSegment γ (PoissonModel.segment ε hε ω s)
    simp only [PoissonModel.segment, rotateSegment, hp s, hm s]

#print axioms Q32.RotationGeometry.mirrorRotation_of_slot_transport
#print axioms Q32.RotationGeometry.unbounded_rotate
#print axioms Q32.RotationGeometry.flightStep_rotate
#print axioms Q32.RotationGeometry.globalTrace_rotate
#print axioms Q32.RotationGeometry.markedRotation_add
#print axioms Q32.RotationGeometry.measurable_configurationRotation
#print axioms Q32.RotationGeometry.carrier_rotateSegment
#print axioms Q32.RotationGeometry.endpoints_rotateSegment
#print axioms Q32.RotationGeometry.relativeInterior_rotateSegment
end Q32.RotationGeometry

namespace Q32.RotationTransfer

/-- Physical covariance really transfers to the fixed operational recursion:
clock regularity comes from the existence bridge, and the position is identified
using realization plus uniqueness. No assumption that singular data are null. -/
theorem trueEscape_rotate (E F : MirrorEnvironment) (γ : Direction)
    (h : RotationGeometry.MirrorRotation E F γ) (z : Phase)
    (hz : Billiard.TrueEscape E z) :
    Billiard.TrueEscape F (RotationGeometry.rotatePhase γ z) := by
  have hphysical := Billiard.position_realizes_globalTrace E z hz.1
  have hrotated := RotationGeometry.globalTrace_rotate E F γ h z
    (fun t : ℝ≥0 => Billiard.position E z (t : ℝ)) hphysical
  have hregular := (Billiard.regular_iff_globalTrace F
    (RotationGeometry.rotatePhase γ z)).mpr ⟨_, hrotated⟩
  have hactual := Billiard.position_realizes_globalTrace F
    (RotationGeometry.rotatePhase γ z) hregular
  have heq := Billiard.globalTrace_unique F (RotationGeometry.rotatePhase γ z)
    (fun t : ℝ≥0 => RotationGeometry.planeRotation γ (Billiard.position E z (t : ℝ)))
    (fun t : ℝ≥0 => Billiard.position F (RotationGeometry.rotatePhase γ z) (t : ℝ))
    hrotated hactual
  refine ⟨hregular, ?_⟩
  intro n
  obtain ⟨t, ht, hnt⟩ := hz.2 n
  refine ⟨t, ht, ?_⟩
  have hpoint := congrFun heq ⟨t, ht⟩
  change RotationGeometry.planeRotation γ (Billiard.position E z t) =
    Billiard.position F (RotationGeometry.rotatePhase γ z) t at hpoint
  rw [← hpoint, (RotationGeometry.planeRotation γ).norm_map]
  exact hnt

/-- Clock regularity is equivalent under genuine geometric matching. The
reverse uses the inverse mirror matching, so nonregular failures are preserved. -/
theorem regular_rotate_iff (E F : MirrorEnvironment) (γ : Direction)
    (h : RotationGeometry.MirrorRotation E F γ) (z : Phase) :
    Billiard.RegularInitial F (RotationGeometry.rotatePhase γ z) ↔
      Billiard.RegularInitial E z := by
  have transfer (E' F' : MirrorEnvironment) (δ : Direction)
      (h' : RotationGeometry.MirrorRotation E' F' δ) (z' : Phase)
      (hz' : Billiard.RegularInitial E' z') :
      Billiard.RegularInitial F' (RotationGeometry.rotatePhase δ z') := by
    obtain ⟨X, hX⟩ := (Billiard.regular_iff_globalTrace E' z').mp hz'
    exact (Billiard.regular_iff_globalTrace F'
      (RotationGeometry.rotatePhase δ z')).mpr
        ⟨_, RotationGeometry.globalTrace_rotate E' F' δ h' z' X hX⟩
  constructor
  · intro hz
    simpa only [RotationGeometry.rotatePhase_neg_apply] using
      transfer F E (-γ) h.symm (RotationGeometry.rotatePhase γ z) hz
  · exact transfer E F γ h z

/-- TrueEscape covariance includes nonregular initial data: it is an iff on
all states, not an assertion after deleting an unproved exceptional set. -/
theorem trueEscape_rotate_iff (E F : MirrorEnvironment) (γ : Direction)
    (h : RotationGeometry.MirrorRotation E F γ) (z : Phase) :
    Billiard.TrueEscape F (RotationGeometry.rotatePhase γ z) ↔
      Billiard.TrueEscape E z := by
  constructor
  · intro hz
    simpa only [RotationGeometry.rotatePhase_neg_apply] using
      trueEscape_rotate F E (-γ) h.symm (RotationGeometry.rotatePhase γ z) hz
  · exact trueEscape_rotate E F γ h z

/-- The genuine geometric bad predicate, including every nonregular failure in
an unbounded component, transforms on all states. -/
theorem bad_rotate_iff (E F : MirrorEnvironment) (γ : Direction)
    (h : RotationGeometry.MirrorRotation E F γ) (z : Phase) :
    (InUnboundedComponent F (RotationGeometry.rotatePhase γ z).1 ∧
      ¬ Billiard.TrueEscape F (RotationGeometry.rotatePhase γ z)) ↔
    (InUnboundedComponent E z.1 ∧ ¬ Billiard.TrueEscape E z) := by
  exact and_congr (RotationGeometry.unbounded_rotate E F γ h z.1)
    (not_congr (trueEscape_rotate_iff E F γ h z))

#print axioms Q32.RotationTransfer.trueEscape_rotate
#print axioms Q32.RotationTransfer.regular_rotate_iff
#print axioms Q32.RotationTransfer.trueEscape_rotate_iff
#print axioms Q32.RotationTransfer.bad_rotate_iff
end Q32.RotationTransfer
