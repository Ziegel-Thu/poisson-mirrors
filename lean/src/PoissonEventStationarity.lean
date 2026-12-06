import TranslationTransfer

/-! Paper §4: stationarity of the actual bad event is composed from the actual
marked configuration law, canonical event pullbacks, and genuine translations.
The generic configuration transport and reboxing interfaces live in the separate
upstream ConfigurationTransport module to keep this dependency graph acyclic. -/
noncomputable section
open MeasureTheory
namespace Q32.SModel

/-- Actual event stationarity; no nullity or origin conclusion is an input. -/
theorem bad_probability_stationary (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) (x : Plane) (α : Direction) :
    PoissonModel.rawLaw μ {ω | RandomBilliard.badPhase ε hε ω (x, α)} =
      PoissonModel.rawLaw μ (RandomBilliard.badEvent ε hε α) := by
  exact TranslationTransfer.bad_probability_stationary μ ε hε x α

#print axioms Q32.SModel.bad_probability_stationary
end Q32.SModel
