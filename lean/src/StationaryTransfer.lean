import BilliardBridge
import LocalEscape
import StationaryTonelli
import PoissonGeometry
import PoissonEventMeasurable
import PoissonEventStationarity

/-! Paper §4: frozen S assembled from explicit direct subtheorems.
Auxiliary placeholder proofs are not model fields or extra inputs to S. -/
noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.SAssembly

/-- The physical-to-operational connection really calls all three independent
bridges; no one of them is silently treated as a definitional identity. -/
theorem trueEscape_of_globalTrace_unbounded (E : MirrorEnvironment) (z : Phase)
    (X : ℝ≥0 → Plane) (hX : Billiard.GlobalTrace E z X)
    (hunbounded : ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < ‖X t‖) :
    Billiard.TrueEscape E z := by
  have hregular : Billiard.RegularInitial E z :=
    (Billiard.regular_iff_globalTrace E z).mpr ⟨X, hX⟩
  have hactual := Billiard.position_realizes_globalTrace E z hregular
  have heq := Billiard.globalTrace_unique E z X
    (fun t : ℝ≥0 => Billiard.position E z (t : ℝ)) hX hactual
  refine ⟨hregular, ?_⟩
  intro n
  obtain ⟨t, ht⟩ := hunbounded n
  refine ⟨(t : ℝ), t.property, ?_⟩
  have hpoint := congrFun heq t
  rw [← hpoint]
  exact ht

/-- Genuine closure confinement rules out escape in a bounded component. -/
theorem trueEscape_in_unboundedComponent (E : MirrorEnvironment) (z : Phase)
    (hescape : Billiard.TrueEscape E z) : InUnboundedComponent E z.1 := by
  refine ⟨hescape.1.1, ?_⟩
  intro hbounded
  have hactual := Billiard.position_realizes_globalTrace E z hescape.1
  have hrange : Bornology.IsBounded
      ((Billiard.position E z) '' Set.Ici (0 : ℝ)) := by
    apply hbounded.closure.subset
    rintro _ ⟨t, ht, rfl⟩
    exact Geometry.globalTrace_mem_component_closure E z
      (fun s : ℝ≥0 => Billiard.position E z (s : ℝ)) hactual ⟨t, ht⟩
  exact (escapes_iff_unbounded_forwardRange (Billiard.position E z)).mp hescape.2 hrange

/-- Apply the physical deterministic local theorem to each genuinely sampled
Poisson environment, then connect its traces to the fixed recursion. -/
theorem ae_no_bad_phase (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
        ¬ RandomBilliard.badPhase ε hε ω z := by
  filter_upwards [SModel.poisson_ae_geometry μ ε hε] with ω hω
  have hlocal := Geometry.locally_finite_globalTrace_escape
    (RandomBilliard.environment ε hε ω) hω.1
    (PoissonModel.environment_uniformlyBoundedLengths ε hε ω)
  filter_upwards [hlocal] with z hz
  intro hbad
  obtain ⟨X, hX, hunbounded⟩ := hz hbad.1
  exact hbad.2 (trueEscape_of_globalTrace_unbounded
    (RandomBilliard.environment ε hε ω) z X hX hunbounded)

end Q32.SAssembly

namespace Q32

/-- Direction average, separately for each fixed positive length and mark law.
No deterministic escape or stationarity conclusion is an input. -/
theorem origin_direction_average
    (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    RandomBilliard.directionAverageStatement μ ε hε ∧
      RandomBilliard.averagedProbabilityStatement μ ε hε := by
  have horigin : ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      (0 : Plane) ∈ (RandomBilliard.environment ε hε ω).vacant := by
    filter_upwards [SModel.poisson_ae_geometry μ ε hε] with ω hω
    exact hω.2
  have haverage := SMeasure.direction_average_of_phase_null μ ε hε
    (SModel.bad_phase_measurable ε hε) (SModel.escape_phase_measurable ε hε)
    horigin (SAssembly.ae_no_bad_phase μ ε hε)
    (SModel.bad_probability_stationary μ ε hε)
    (fun ω z => SAssembly.trueEscape_in_unboundedComponent
      (RandomBilliard.environment ε hε ω) z)
  have hunbounded : MeasurableSet (RandomBilliard.unboundedEvent ε hε) := by
    exact (SModel.unbounded_position_measurable ε hε).preimage
      (measurable_id.prodMk measurable_const)
  exact ⟨haverage, SMeasure.averaged_probability_of_direction_average μ ε hε
    (SModel.escape_phase_measurable ε hε) hunbounded haverage⟩

#print axioms Q32.SModel.poisson_ae_originVacant
#print axioms Q32.Billiard.globalTrace_unique
#print axioms Q32.SMeasure.averaged_probability_of_direction_average
#print axioms Q32.SAssembly.trueEscape_of_globalTrace_unbounded
#print axioms Q32.SAssembly.trueEscape_in_unboundedComponent
#print axioms Q32.SAssembly.ae_no_bad_phase
#print axioms Q32.origin_direction_average

end Q32
