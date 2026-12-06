import Defs

/-!
# First-contact billiards and an independent global trace specification

The environment is an arbitrary locally finite family of genuine segments of
positive, not necessarily equal or uniformly bounded, lengths.  The recursive
states are determined solely by that geometry and the initial phase.  Classical
choice is used only after existence of a first contact / ordinary mirror has been
established; it is not a measurability assertion.

The position function is a total *technical extension*: negative times and a
failure of convergence of the finite-prefix sequence use the initial position.
Non-free finite prefixes stop at their last known position.  In particular,
neither that stop nor the convergence-failure default is asserted to be physical
reflection.  It remains to prove convergence and the bridge to `GlobalTrace`
on the separately defined clock-covering `RegularInitial` set.

The quotient-periodic doubling and angle projection below adapt the actual
formulas in the read-only reference `../lean/src/ProbabilityMirrorReflection.lean`
and `../lean/src/ProbabilityMarkedRigidIntensity.lean`; this module imports
neither of them.
-/

noncomputable section

open Set Filter
open scoped NNReal Topology Classical

namespace Q32.Billiard

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The genuine unit velocity in the oriented direction. -/
def velocity (α : Direction) : Plane := ((α.toCircle : Circle) : ℂ)

@[simp] theorem norm_velocity (α : Direction) : ‖velocity α‖ = 1 := by
  simp [velocity]

private theorem double_periodic : Function.Periodic
    (fun θ : ℝ => ((2 * θ : ℝ) : Direction)) Real.pi := by
  intro θ
  dsimp only
  have hz : ((2 * Real.pi : ℝ) : Direction) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (2 * Real.pi)).2
    exact ⟨1, by simp⟩
  have h : 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi := by ring
  rw [h, Real.Angle.coe_add, hz, add_zero]

/-- Doubling is well defined from the unoriented π-circle to the 2π-circle. -/
def doubleInclination (ϕ : Inclination) : Direction := double_periodic.lift ϕ

@[simp] theorem doubleInclination_coe (θ : ℝ) :
    doubleInclination (θ : Inclination) = ((2 * θ : ℝ) : Direction) := rfl

/-- Specular reflection in an unoriented line, α ↦ 2ϕ − α modulo 2π. -/
def reflect (ϕ : Inclination) (α : Direction) : Direction := doubleInclination ϕ - α

private theorem inclination_periodic : Function.Periodic
    (fun θ : ℝ => (θ : Inclination)) (2 * Real.pi) := by
  intro θ
  dsimp only
  rw [AddCircle.coe_add]
  have hz : ((2 * Real.pi : ℝ) : Inclination) = 0 := by
    apply (AddCircle.coe_eq_zero_iff Real.pi).2
    exact ⟨2, by simp [zsmul_eq_mul]⟩
  rw [hz, add_zero]

/-- Forget the orientation of a direction, modulo π. -/
def directionInclination (α : Direction) : Inclination := inclination_periodic.lift α

@[simp] theorem directionInclination_coe (θ : ℝ) :
    directionInclination (θ : Direction) = (θ : Inclination) := rfl

/-- The velocity is not parallel to the (unoriented) mirror line. -/
def NonTangent (ϕ : Inclination) (α : Direction) : Prop :=
  directionInclination α ≠ ϕ

/-- The directed unit-speed ray, parameterized by elapsed real time. -/
def ray (z : Phase) (t : ℝ) : Plane := z.1 + t • velocity z.2

/-- The least strictly positive contact with the entire mirror union. -/
def FirstContact (E : MirrorEnvironment) (z : Phase) (τ : ℝ) : Prop :=
  0 < τ ∧ ray z τ ∈ E.mirrors ∧
    ∀ t : ℝ, 0 < t → t < τ → ray z t ∉ E.mirrors

theorem firstContact_unique {E : MirrorEnvironment} {z : Phase} {τ σ : ℝ}
    (hτ : FirstContact E z τ) (hσ : FirstContact E z σ) : τ = σ := by
  apply le_antisymm
  · by_contra h
    exact hτ.2.2 σ hσ.1 (lt_of_not_ge h) hσ.2.1
  · by_contra h
    exact hσ.2.2 τ hτ.1 (lt_of_not_ge h) hτ.2.1

/-- A contact on exactly one mirror, in its relative interior, non-tangentially. -/
def OrdinaryContact (E : MirrorEnvironment) (x : Plane) (α : Direction)
    (i : E.Index) : Prop :=
  x ∈ (E.mirror i).relativeInterior ∧
    (∀ j : E.Index, j ≠ i → x ∉ (E.mirror j).carrier) ∧
    NonTangent (E.mirror i).inclination α

theorem ordinaryContact_unique {E : MirrorEnvironment} {x : Plane} {α : Direction}
    {i j : E.Index} (hi : OrdinaryContact E x α i) (hj : OrdinaryContact E x α j) :
    i = j := by
  by_contra hne
  apply hi.2.1 j (Ne.symm hne)
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (E.mirror j).inclination
  have hx := hj.1
  rw [(E.mirror j).relativeInterior_of_angle θ hθ] at hx
  rw [(E.mirror j).carrier_of_angle θ hθ]
  exact (openSegment_subset_segment ℝ _ _) hx

/-- No future strictly positive hit, including hits on endpoints/intersections. -/
def FreeFrom (E : MirrorEnvironment) (z : Phase) : Prop :=
  ∀ t : ℝ, 0 < t → ray z t ∉ E.mirrors

/-- One ordinary first-contact reflection, for use in the independent specification. -/
def FlightStep (E : MirrorEnvironment) (p q : Phase) (τ : ℝ) (i : E.Index) : Prop :=
  FirstContact E p τ ∧ OrdinaryContact E (ray p τ) p.2 i ∧
    q = (ray p τ, reflect (E.mirror i).inclination p.2)

inductive Status where
  | live | free | singular | invalid
  deriving DecidableEq, Repr

/-- `pose` is the initial pose of the next ray for live and free states. -/
structure FlightState where
  clock : ℝ≥0
  pose : Phase
  status : Status

/-- Points initially on any mirror are invalid, not an initially reflecting ray. -/
def initialState (E : MirrorEnvironment) (z : Phase) : FlightState :=
  if z.1 ∈ E.vacant then ⟨0, z, .live⟩ else ⟨0, z, .invalid⟩

/-- Fixed geometric transition. A first hit that is not ordinary reaches that
hit and becomes singular. If hits exist but there is no first positive hit,
the transition is invalid at the old clock and pose, not free. Singular and
invalid states are absorbing. Free states are also kept at their ray origin and
clock, while the prefix construction below follows their entire infinite ray. -/
def step (E : MirrorEnvironment) (s : FlightState) : FlightState :=
  match s.status with
  | .live =>
      if h : ∃ τ : ℝ, FirstContact E s.pose τ then
        let τ := Classical.choose h
        let hit := ray s.pose τ
        let clock := s.clock + ⟨τ, le_of_lt (Classical.choose_spec h).1⟩
        if hi : ∃ i : E.Index, OrdinaryContact E hit s.pose.2 i then
          let i := Classical.choose hi
          ⟨clock, (hit, reflect (E.mirror i).inclination s.pose.2), .live⟩
        else
          ⟨clock, (hit, s.pose.2), .singular⟩
      else if FreeFrom E s.pose then
        ⟨s.clock, s.pose, .free⟩
      else
        ⟨s.clock, s.pose, .invalid⟩
  | .free => s
  | .singular => s
  | .invalid => s

/-- Terminal markers do not invent another collision or advance the clock. -/
theorem step_of_free (E : MirrorEnvironment) (s : FlightState) (hs : s.status = .free) :
    step E s = s := by simp [step, hs]

theorem step_of_singular (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .singular) : step E s = s := by simp [step, hs]

theorem step_of_invalid (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .invalid) : step E s = s := by simp [step, hs]

/-- If there are hits but no least positive hit, the old clock and pose are
retained and the result is invalid, never free. -/
theorem step_live_nonminimal (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .live) (hfirst : ¬ ∃ τ, FirstContact E s.pose τ)
    (hnotfree : ¬ FreeFrom E s.pose) :
    step E s = ⟨s.clock, s.pose, .invalid⟩ := by simp [step, hs, hfirst, hnotfree]

theorem step_live_free (E : MirrorEnvironment) (s : FlightState)
    (hs : s.status = .live) (hfirst : ¬ ∃ τ, FirstContact E s.pose τ)
    (hfree : FreeFrom E s.pose) :
    step E s = ⟨s.clock, s.pose, .free⟩ := by simp [step, hs, hfirst, hfree]

/-- Iteration of the fixed transition, never a supplied trajectory. -/
def state (E : MirrorEnvironment) (z : Phase) : ℕ → FlightState
  | 0 => initialState E z
  | n + 1 => step E (state E z n)

/-- Finite concatenation. For a live-to-live or live-to-singular transition,
follow the incoming ray until its next clock and stop at the contact afterward.
A free transition, or an already free state, gives the whole infinite ray.
For non-free failure states the stationary tail is purely technical. -/
def prefixPosition (E : MirrorEnvironment) (z : Phase) : ℕ → ℝ → Plane
  | 0 => fun _ => z.1
  | n + 1 => fun t =>
      let s := state E z n
      let next := state E z (n + 1)
      if t ≤ (s.clock : ℝ) then
        prefixPosition E z n t
      else if s.status = .free ∨ next.status = .free then
        ray s.pose (t - (s.clock : ℝ))
      else if t ≤ (next.clock : ℝ) then
        ray s.pose (t - (s.clock : ℝ))
      else
        next.pose.1

/-- Once a free state is reached, every following prefix represents the real
infinite forward ray, not the stationary origin of the stored free state. -/
theorem prefixPosition_of_free (E : MirrorEnvironment) (z : Phase) (n : ℕ) (t : ℝ)
    (hs : (state E z n).status = .free) (ht : ((state E z n).clock : ℝ) < t) :
    prefixPosition E z (n + 1) t =
      ray (state E z n).pose (t - ((state E z n).clock : ℝ)) := by
  simp [prefixPosition, not_le_of_gt ht, hs]

/-- Total all-time position: negative time is the initial position. At each
nonnegative time choose the (necessarily unique, in the Hausdorff plane) limit
of the finite-prefix sequence if it exists, and otherwise use the initial
position. The default is technical, not a physical continuation. Neither the
existence of this limit nor its agreement with a global trace is assumed here. -/
def position (E : MirrorEnvironment) (z : Phase) (t : ℝ) : Plane :=
  if t < 0 then z.1
  else if h : ∃ x : Plane, Tendsto (fun n : ℕ => prefixPosition E z n t) atTop (𝓝 x) then
    Classical.choose h
  else z.1

/-- Clock coverage, independent of the specification below. For a free state,
its entire remaining ray supplies coverage, despite its stationary clock. -/
def RegularInitial (E : MirrorEnvironment) (z : Phase) : Prop :=
  z.1 ∈ E.vacant ∧ ∀ T : ℝ, ∃ n : ℕ,
    T ≤ ((state E z n).clock : ℝ) ∨ (state E z n).status = .free

/-- Escape only for clock-regular initial data, in the sense of unbounded
forward range, not convergence to infinity. -/
def TrueEscape (E : MirrorEnvironment) (z : Phase) : Prop :=
  RegularInitial E z ∧ Q32.Escapes (position E z)

/-- Independent relational specification: the supplied `X` is a witness, not
an input field to the model. Each finite leg has a positive first-contact
ordinary specular step; afterward there is either a genuine infinite free ray,
or infinitely many such legs whose clocks cover every finite time. -/
def GlobalTrace (E : MirrorEnvironment) (z : Phase) (X : ℝ≥0 → Plane) : Prop :=
  z.1 ∈ E.vacant ∧
    ∃ (q : ℕ → Phase) (T : ℕ → ℝ≥0),
      q 0 = z ∧ T 0 = 0 ∧
        ((∃ N : ℕ,
            (∀ n, n < N → ∃ i : E.Index,
              FlightStep E (q n) (q (n + 1))
                ((T (n + 1) : ℝ) - (T n : ℝ)) i) ∧
            FreeFrom E (q N) ∧
            (∀ n, n < N → ∀ t : ℝ≥0, T n ≤ t → t ≤ T (n + 1) →
              X t = ray (q n) ((t : ℝ) - (T n : ℝ))) ∧
            (∀ t : ℝ≥0, T N ≤ t →
              X t = ray (q N) ((t : ℝ) - (T N : ℝ)))) ∨
         ((∀ n, ∃ i : E.Index,
              FlightStep E (q n) (q (n + 1))
                ((T (n + 1) : ℝ) - (T n : ℝ)) i) ∧
          (∀ t : ℝ≥0, ∃ n, t ≤ T (n + 1)) ∧
          (∀ n, ∀ t : ℝ≥0, T n ≤ t → t ≤ T (n + 1) →
              X t = ray (q n) ((t : ℝ) - (T n : ℝ)))))

/-- Precisely stated bridge obligations; these definitions do not prove them. -/
def regular_iff_globalTraceStatement : Prop :=
  ∀ (E : MirrorEnvironment) (z : Phase),
    RegularInitial E z ↔ ∃ X : ℝ≥0 → Plane, GlobalTrace E z X

def position_realizes_globalTraceStatement : Prop :=
  ∀ (E : MirrorEnvironment) (z : Phase), RegularInitial E z →
    GlobalTrace E z (fun t : ℝ≥0 => position E z (t : ℝ))

def globalTrace_uniqueStatement : Prop :=
  ∀ (E : MirrorEnvironment) (z : Phase) (X Y : ℝ≥0 → Plane),
    GlobalTrace E z X → GlobalTrace E z Y → X = Y

end Q32.Billiard
