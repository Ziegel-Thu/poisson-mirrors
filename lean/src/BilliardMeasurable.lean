import PoissonModel
import Billiard

/-!
# Concrete random billiard events and explicit unproved interface obligations

The sample law is the actual unit-cell marked Poisson product law, and every
geometric event below uses its active-slot mirror environment and the fixed
first-contact recursion in `Billiard`. No arbitrary event/flow is a parameter.

The module name does NOT claim that its events have already been proved
measurable. Declarations ending in `Statement` are propositions naming remaining
proof obligations, NOT theorems, axioms, or fields assumed to hold. In particular,
existential `GlobalTrace` specifications do not imply Borel measurability.

The raw, grid-labelled sample is not declared translation/rotation invariant.
Its counting-measure pushforward is the configuration law. Passing events to
that law requires a separate measurable factorization and covariance proof.
-/

noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- Haar probability on oriented directions, not unnormalized angular volume. -/
def angleHaar : Measure Direction := AddCircle.haarAddCircle (T := 2 * Real.pi)

instance angleHaar_isProbabilityMeasure : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Haar probability on unoriented mirror inclinations. -/
def uniformInclination : Measure Inclination := AddCircle.haarAddCircle (T := Real.pi)

instance uniformInclination_isProbabilityMeasure : IsProbabilityMeasure uniformInclination := by
  unfold uniformInclination
  infer_instance

/-- The preliminary nat-threshold predicate is exactly unbounded forward
position range, the paper's notion of escape. This is not a flow theorem. -/
theorem escapes_iff_unbounded_forwardRange (γ : ℝ → Plane) :
    Escapes γ ↔ ¬ Bornology.IsBounded (γ '' Set.Ici (0 : ℝ)) := by
  rw [escapes_iff_not_boundedForward]
  apply not_congr
  constructor
  · rintro ⟨R, hR⟩
    apply (Metric.isBounded_iff_subset_closedBall (0 : Plane)).2
    refine ⟨R, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR t ht
  · intro h
    obtain ⟨R, hR⟩ := h.subset_closedBall (0 : Plane)
    refine ⟨R, ?_⟩
    intro t ht
    have hp := hR (Set.mem_image_of_mem γ ht)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp

namespace RandomBilliard

abbrev Sample := PoissonModel.Raw

/-- The actual sampled, whole-segment mirror family, not an input environment. -/
def environment (ε : ℝ) (hε : 0 < ε) (ω : Sample) : MirrorEnvironment :=
  PoissonModel.environment ε hε ω

/-- Operational clock-coverage regularity, not existential trace measurability. -/
def regularEvent (ε : ℝ) (hε : 0 < ε) (α : Direction) : Set Sample :=
  {ω | Billiard.RegularInitial (environment ε hε ω) (0, α)}

/-- Genuine topological unbounded-component event at the origin. -/
def unboundedEvent (ε : ℝ) (hε : 0 < ε) : Set Sample :=
  {ω | InUnboundedComponent (environment ε hε ω) 0}

/-- Fixed recursion's forward unboundedness, with failure explicitly set to false.
Its physical interpretation still requires the independent realization bridge. -/
def escapeEvent (ε : ℝ) (hε : 0 < ε) (α : Direction) : Set Sample :=
  {ω | Billiard.TrueEscape (environment ε hε ω) (0, α)}

/-- Concrete bad phase states; singular/nonregular states are included until
proved negligible, not silently discarded. -/
def badPhase (ε : ℝ) (hε : 0 < ε) (ω : Sample) (z : Phase) : Prop :=
  InUnboundedComponent (environment ε hε ω) z.1 ∧
    ¬ Billiard.TrueEscape (environment ε hε ω) z

def badEvent (ε : ℝ) (hε : 0 < ε) (α : Direction) : Set Sample :=
  {ω | badPhase ε hε ω (0, α)}

/-- Definition-level identity only, not a null-measure assertion. -/
theorem badEvent_eq (ε : ℝ) (hε : 0 < ε) (α : Direction) :
    badEvent ε hε α = unboundedEvent ε hε \ escapeEvent ε hε α := by
  rfl

/-- Independent of the clock-coverage definition: physical piecewise-ray spec. -/
def physicalTraceEvent (ε : ℝ) (hε : 0 < ε) (α : Direction) : Set Sample :=
  {ω | ∃ X : ℝ≥0 → Plane, Billiard.GlobalTrace (environment ε hε ω) (0, α) X}

/-! ## Precise remaining obligations (none asserted as a theorem) -/

def regularEventMeasurableStatement (ε : ℝ) (hε : 0 < ε) : Prop :=
  MeasurableSet {p : Sample × Phase |
    Billiard.RegularInitial (environment ε hε p.1) p.2}

def positionMeasurableStatement (ε : ℝ) (hε : 0 < ε) : Prop :=
  Measurable (fun p : Sample × (Phase × ℝ) =>
    Billiard.position (environment ε hε p.1) p.2.1 p.2.2)

def escapeMeasurableStatement (ε : ℝ) (hε : 0 < ε) : Prop :=
  MeasurableSet {p : Sample × Phase |
    Billiard.TrueEscape (environment ε hε p.1) p.2}

def unboundedMeasurableStatement (ε : ℝ) (hε : 0 < ε) : Prop :=
  MeasurableSet {p : Sample × Plane | InUnboundedComponent (environment ε hε p.1) p.2}

/-- Needed before treating nonregular defaults as negligible in dynamics. -/
def aeRegularPhaseStatement (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : Prop :=
  ∀ᵐ ω ∂PoissonModel.rawLaw μ, ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
    Billiard.RegularInitial (environment ε hε ω) z

/-- Explicit measurable factorization obligation, not a presumed stationarity
field on the grid-labelled sample. -/
def escapeConfigurationFactorStatement (ε : ℝ) (hε : 0 < ε) (α : Direction) : Prop :=
  ∃ B : Set (Measure (Plane × Inclination)), MeasurableSet B ∧
    ∀ ω : Sample, (ω ∈ escapeEvent ε hε α ↔ PoissonModel.counting ω ∈ B)

/-- Almost-sure environment statement, separately for each fixed positive ε. -/
def directionAverageStatement (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : Prop :=
  ∀ᵐ ω ∂PoissonModel.rawLaw μ,
    angleHaar {α | ω ∈ escapeEvent ε hε α} =
      (if ω ∈ unboundedEvent ε hε then 1 else 0)

def averagedProbabilityStatement (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) : Prop :=
  (∫⁻ α, PoissonModel.rawLaw μ (escapeEvent ε hε α) ∂angleHaar) =
    PoissonModel.rawLaw μ (unboundedEvent ε hε)

/-- For each prescribed deterministic direction under uniform inclination only.
There is no assertion of one full-probability set working for all directions. -/
def uniformFixedDirectionStatement (ε : ℝ) (hε : 0 < ε) (α : Direction) : Prop :=
  PoissonModel.rawLaw uniformInclination (escapeEvent ε hε α) =
      PoissonModel.rawLaw uniformInclination (unboundedEvent ε hε) ∧
    PoissonModel.rawLaw uniformInclination (badEvent ε hε α) = 0

#print axioms Q32.angleHaar
#print axioms Q32.angleHaar_isProbabilityMeasure
#print axioms Q32.escapes_iff_unbounded_forwardRange
#print axioms Q32.uniformInclination
#print axioms Q32.RandomBilliard.escapeEvent
#print axioms Q32.RandomBilliard.badEvent_eq
#print axioms Q32.RandomBilliard.physicalTraceEvent
#print axioms Q32.RandomBilliard.directionAverageStatement

end RandomBilliard
end Q32
