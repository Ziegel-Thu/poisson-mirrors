import RotationMeasure
import RotationLaw
import PoissonEventMeasurable
import PoissonEventStationarity
import BilliardBridge
import LocalEscape

/-!
Paper §4, equation (3). The input is the separate environment-a.e. direction
average theorem. All events here use `TrueEscape`: singular, invalid and
clock-accumulating data have NOT been silently discarded. In particular, the
bad event below includes every nonregular state in an unbounded component.

The grid-labelled raw law is never asserted rotation invariant. Rotation acts
on marked counting configurations, with a separate measurable event bridge.
The remaining geometric bridge must also supply bounded-component closure
confinement, including reflection instants, before escape can imply vacancy
unboundedness.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Q32

namespace RotationTransfer

/-- Actual rotation of centers and of unoriented marks. -/
def markedRotation (γ : Direction) (p : PoissonModel.Marked) : PoissonModel.Marked :=
  RotationGeometry.markedRotation γ p

/-- The rotation acts on the actual counting-measure pushforward, not Raw. -/
def configurationRotation (γ : Direction)
    (ξ : Measure PoissonModel.Marked) : Measure PoissonModel.Marked :=
  RotationGeometry.configurationRotation γ ξ

/-- §4: the genuine escape event, jointly in environment and angle, is Borel.
This is a shared foundation obligation, not a field of a random model. -/
theorem joint_escape_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {p : RandomBilliard.Sample × Direction |
      p.1 ∈ RandomBilliard.escapeEvent ε hε p.2} := by
  exact (SModel.escape_phase_measurable ε hε).preimage
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- §4: measurability of the genuine topological unbounded component event. -/
theorem unbounded_measurable (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet (RandomBilliard.unboundedEvent ε hε) := by
  exact (SModel.unbounded_position_measurable ε hε).preimage
    (measurable_id.prodMk measurable_const)

/-- The uniform marked Poisson *configuration* law is rotation invariant.
The shared general intensity-transport theorem is actually instantiated below;
its remaining proof obligation is tracked upstream, not assumed as a model field. -/
theorem uniform_configuration_rotation_invariant (γ : Direction) :
    MeasurePreserving (configurationRotation γ)
      (PoissonModel.markedPoissonLaw uniformInclination)
      (PoissonModel.markedPoissonLaw uniformInclination) := by
  exact RotationLaw.uniform_configuration_rotation_invariant
    (fun T hT hIntensity => SModel.transport_configurationLaw
      uniformInclination uniformInclination T hT hIntensity) γ

/-- Instantiate the shared multiplicity-preserving rebox theorem with actual
plane/mark rotations, then turn its slot data into geometric mirror matching. -/
theorem rotated_representative (ε : ℝ) (hε : 0 < ε)
    (γ : Direction) (ω : PoissonModel.Raw) :
    ∃ ω' : PoissonModel.Raw,
      PoissonModel.counting ω' =
        RotationGeometry.configurationRotation γ (PoissonModel.counting ω) ∧
      Nonempty (RotationGeometry.MirrorRotation
        (RandomBilliard.environment ε hε ω)
        (RandomBilliard.environment ε hε ω') γ) := by
  obtain ⟨ω', e, hp, hm, hcount⟩ := SModel.rebox_marked_configuration
    (RotationGeometry.planeRotation γ).toIsometryEquiv
    (RotationLaw.inclinationRotation γ) ω
  exact ⟨ω', hcount,
    ⟨RotationGeometry.mirrorRotation_of_slot_transport ε hε ω ω' γ e hp hm⟩⟩

/-- Actual representability is invariant on the entire ambient measure space.
Both implications use genuine reboxing; no validity tag is postulated. -/
theorem configuration_representable_rotate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (γ : Direction) :
    SModel.configurationRepresentable (configurationRotation γ η) ↔
      SModel.configurationRepresentable η := by
  constructor
  · rintro ⟨ω, hω⟩
    obtain ⟨ω', hcount, _⟩ := rotated_representative ε hε (-γ) ω
    refine ⟨ω', ?_⟩
    rw [hcount, hω]
    exact RotationLaw.configurationRotation_neg_apply γ η
  · rintro ⟨ω, hω⟩
    obtain ⟨ω', hcount, _⟩ := rotated_representative ε hε γ ω
    exact ⟨ω', hcount.trans (congrArg (RotationGeometry.configurationRotation γ) hω)⟩

/-- Covariance of the shared canonical existential event, on all ambient
measures, including ones with no Raw representative. No Borel assertion is used. -/
theorem configuration_escape_rotate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (γ : Direction) (z : Phase) :
    SModel.configurationEscape ε hε (configurationRotation γ η)
      (RotationGeometry.rotatePhase γ z) ↔ SModel.configurationEscape ε hε η z := by
  exact represented_phase_rotate_iff ε hε
    (fun ω z => Billiard.TrueEscape (RandomBilliard.environment ε hε ω) z)
    (rotated_representative ε hε)
    (fun ω ω' δ h z => trueEscape_rotate_iff
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') δ h z)
    η γ z

/-- The shared canonical unbounded component event transforms by the actual
plane isometry, not by a proxy graph or a label-space measure-preserving map. -/
theorem configuration_unbounded_rotate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (γ : Direction) (x : Plane) :
    SModel.configurationUnbounded ε hε (configurationRotation γ η)
      (RotationGeometry.planeRotation γ x) ↔ SModel.configurationUnbounded ε hε η x := by
  exact represented_phase_rotate_iff ε hε
    (fun ω z => InUnboundedComponent (RandomBilliard.environment ε hε ω) z.1)
    (rotated_representative ε hε)
    (fun ω ω' δ h z => RotationGeometry.unbounded_rotate
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') δ h z.1)
    η γ (x, 0)

/-- Full-ambient covariance of the concrete canonical bad event. Its complement
of TrueEscape includes singular/invalid/clock failures, without deleting them. -/
theorem configuration_bad_rotate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (γ : Direction) (z : Phase) :
    SModel.configurationBad ε hε (configurationRotation γ η)
      (RotationGeometry.rotatePhase γ z) ↔ SModel.configurationBad ε hε η z := by
  exact and_congr (configuration_unbounded_rotate ε hε η γ z.1)
    (not_congr (configuration_escape_rotate ε hε η γ z))

/-- Measurable configuration factorization AND geometric covariance of the
actual bad event. Regularity and its failure must both be transported; using
only a regular-trajectory covariance theorem is insufficient for this equality. -/
theorem bad_configuration_bridge (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Direction → Set (Measure PoissonModel.Marked),
      (∀ α, MeasurableSet (B α)) ∧
      (∀ α, PoissonModel.counting ⁻¹' B α = RandomBilliard.badEvent ε hε α) ∧
      (∀ α γ, configurationRotation γ ⁻¹' B (α + γ) = B α) := by
  refine ⟨fun α => {η | SModel.configurationBad ε hε η (0, α)}, ?_, ?_, ?_⟩
  · intro α
    exact (SModel.configuration_bad_measurable ε hε).preimage
      (measurable_id.prodMk measurable_const)
  · intro α
    ext ω
    exact SModel.bad_configuration_pullback ε hε ω (0, α)
  · intro α γ
    ext η
    simpa [RotationGeometry.rotatePhase] using
      configuration_bad_rotate ε hε η γ (0, α)

/-- Bounded vacant components confine every clock-regular trajectory to their
closure, including contact times. Nonregular defaults cannot escape because
`TrueEscape` explicitly requires regularity. No almost-sure deletion is used. -/
theorem escape_subset_unbounded (ε : ℝ) (hε : 0 < ε) (α : Direction) :
    RandomBilliard.escapeEvent ε hε α ⊆ RandomBilliard.unboundedEvent ε hε := by
  intro ω hω
  refine ⟨hω.1.1, ?_⟩
  intro hbounded
  let E := RandomBilliard.environment ε hε ω
  have hactual := Billiard.position_realizes_globalTrace E (0, α) hω.1
  have hrange : Bornology.IsBounded
      ((Billiard.position E (0, α)) '' Set.Ici (0 : ℝ)) := by
    apply hbounded.closure.subset
    rintro _ ⟨t, ht, rfl⟩
    exact Geometry.globalTrace_mem_component_closure E (0, α)
      (fun s : ℝ≥0 => Billiard.position E (0, α) (s : ℝ)) hactual ⟨t, ht⟩
  exact (escapes_iff_unbounded_forwardRange (Billiard.position E (0, α))).mp hω.2 hrange

/-- The real configuration law and event bridge imply constant bad probability. -/
theorem bad_probability_rotation_invariant (ε : ℝ) (hε : 0 < ε)
    (α γ : Direction) :
    PoissonModel.rawLaw uniformInclination (RandomBilliard.badEvent ε hε (α + γ)) =
      PoissonModel.rawLaw uniformInclination (RandomBilliard.badEvent ε hε α) := by
  obtain ⟨B, hB, hfactor, hcov⟩ := bad_configuration_bridge ε hε
  have hpush (a : Direction) :
      PoissonModel.markedPoissonLaw uniformInclination (B a) =
        PoissonModel.rawLaw uniformInclination (RandomBilliard.badEvent ε hε a) := by
    rw [PoissonModel.markedPoissonLaw,
      Measure.map_apply PoissonModel.measurable_counting (hB a), hfactor a]
  rw [← hpush (α + γ), ← hpush α]
  calc
    _ = PoissonModel.markedPoissonLaw uniformInclination
        (configurationRotation γ ⁻¹' B (α + γ)) :=
      ((uniform_configuration_rotation_invariant γ).measure_preimage
        (hB (α + γ)).nullMeasurableSet).symm
    _ = _ := congrArg _ (hcov α γ)

/-- Adapted from the read-only reference ProbabilityRotation.lean: a constant
nonnegative function with zero integral against a probability measure is zero. -/
theorem fixed_bad_zero (ε : ℝ) (hε : 0 < ε)
    (hzero : (∫⁻ α, PoissonModel.rawLaw uniformInclination
      (RandomBilliard.badEvent ε hε α) ∂angleHaar) = 0)
    (α : Direction) :
    PoissonModel.rawLaw uniformInclination (RandomBilliard.badEvent ε hε α) = 0 := by
  have hconst : (fun a => PoissonModel.rawLaw uniformInclination
      (RandomBilliard.badEvent ε hε a)) =
      (fun _ : Direction => PoissonModel.rawLaw uniformInclination
        (RandomBilliard.badEvent ε hε α)) := by
    funext a
    simpa [add_assoc] using bad_probability_rotation_invariant ε hε α (-α + a)
  rw [hconst, lintegral_const, measure_univ, mul_one] at hzero
  exact hzero

end RotationTransfer

/-- Rotation upgrades angular-a.e. escape to each prescribed direction;
it does not assert one conull set valid for every direction. -/
theorem uniform_fixed_direction
    (ε : ℝ) (hε : 0 < ε)
    (haverage : RandomBilliard.directionAverageStatement uniformInclination ε hε)
    (α : Direction) :
    RandomBilliard.uniformFixedDirectionStatement ε hε α := by
  have hzero := RotationTransfer.average_bad_zero ε hε
    (RotationTransfer.joint_escape_measurable ε hε)
    (RotationTransfer.unbounded_measurable ε hε) haverage
  have hbad := RotationTransfer.fixed_bad_zero ε hε hzero α
  constructor
  · exact measure_eq_measure_of_null_sdiff
      (RotationTransfer.escape_subset_unbounded ε hε α) hbad
  · exact hbad

#print axioms Q32.RotationTransfer.rotated_representative
#print axioms Q32.RotationTransfer.configuration_representable_rotate
#print axioms Q32.RotationTransfer.configuration_bad_rotate
#print axioms Q32.RotationTransfer.uniform_configuration_rotation_invariant
#print axioms Q32.RotationTransfer.bad_configuration_bridge
#print axioms Q32.RotationTransfer.regular_rotate_iff
#print axioms Q32.RotationTransfer.trueEscape_rotate_iff
#print axioms Q32.RotationTransfer.bad_rotate_iff
#print axioms Q32.RotationTransfer.average_bad_zero
#print axioms Q32.RotationTransfer.bad_probability_rotation_invariant
#print axioms Q32.RotationTransfer.fixed_bad_zero
#print axioms Q32.uniform_fixed_direction

end Q32
