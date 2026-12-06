import BilliardMeasurable

noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.SMeasure

/-- Tonelli first exchanges environment and phase.  One common good location
then suffices: stationarity transports its null bad-event probabilities to the
origin, and a second Tonelli exchange gives the environment-wise statement. -/
theorem origin_bad_phase_null_of_stationary
    (μ : Measure Inclination) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε)
    (hbad : MeasurableSet {p : PoissonModel.Raw × Phase |
      RandomBilliard.badPhase ε hε p.1 p.2})
    (hphase : ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
        ¬ RandomBilliard.badPhase ε hε ω z)
    (hstationary : ∀ x : Plane, ∀ α : Direction,
      PoissonModel.rawLaw μ {ω | RandomBilliard.badPhase ε hε ω (x, α)} =
        PoissonModel.rawLaw μ (RandomBilliard.badEvent ε hε α)) :
    ∀ᵐ ω ∂PoissonModel.rawLaw μ, ∀ᵐ α ∂angleHaar,
      ¬ RandomBilliard.badPhase ε hε ω (0, α) := by
  have hswap : ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
      ∀ᵐ ω ∂PoissonModel.rawLaw μ,
        ¬ RandomBilliard.badPhase ε hε ω z :=
    (Measure.ae_ae_comm (μ := PoissonModel.rawLaw μ)
      (ν := (volume : Measure Plane).prod angleHaar) hbad.compl).mp hphase
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hswap).exists
  have hzero : ∀ᵐ α ∂angleHaar, ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      ¬ RandomBilliard.badPhase ε hε ω (0, α) := by
    filter_upwards [hx] with α hα
    have hxzero : PoissonModel.rawLaw μ
        {ω | RandomBilliard.badPhase ε hε ω (x, α)} = 0 := by
      simpa only [not_not] using (ae_iff.mp hα)
    apply ae_iff.mpr
    simpa only [not_not, RandomBilliard.badEvent] using
      (hstationary x α).symm.trans hxzero
  have hbadOrigin : MeasurableSet {p : PoissonModel.Raw × Direction |
      ¬ RandomBilliard.badPhase ε hε p.1 (0, p.2)} :=
    hbad.compl.preimage
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact (Measure.ae_ae_comm (μ := PoissonModel.rawLaw μ) (ν := angleHaar)
    hbadOrigin).mpr hzero

/-- Tonelli + stationary location fibers + bounded-component confinement.
None of the inputs is the conclusion at the origin or the direction average. -/
theorem direction_average_of_phase_null
    (μ : Measure Inclination) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε)
    (hbad : MeasurableSet {p : PoissonModel.Raw × Phase |
      RandomBilliard.badPhase ε hε p.1 p.2})
    (hescape : MeasurableSet {p : PoissonModel.Raw × Phase |
      Billiard.TrueEscape (RandomBilliard.environment ε hε p.1) p.2})
    (horigin : ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      (0 : Plane) ∈ (RandomBilliard.environment ε hε ω).vacant)
    (hphase : ∀ᵐ ω ∂PoissonModel.rawLaw μ,
      ∀ᵐ z ∂((volume : Measure Plane).prod angleHaar),
        ¬ RandomBilliard.badPhase ε hε ω z)
    (hstationary : ∀ x : Plane, ∀ α : Direction,
      PoissonModel.rawLaw μ {ω | RandomBilliard.badPhase ε hε ω (x, α)} =
        PoissonModel.rawLaw μ (RandomBilliard.badEvent ε hε α))
    (hconfine : ∀ (ω : PoissonModel.Raw) (z : Phase),
      Billiard.TrueEscape (RandomBilliard.environment ε hε ω) z →
        InUnboundedComponent (RandomBilliard.environment ε hε ω) z.1) :
    RandomBilliard.directionAverageStatement μ ε hε := by
  have hnull := origin_bad_phase_null_of_stationary μ ε hε hbad hphase hstationary
  filter_upwards [hnull] with ω hω
  by_cases hu : ω ∈ RandomBilliard.unboundedEvent ε hε
  · rw [if_pos hu]
    calc
      angleHaar {α | ω ∈ RandomBilliard.escapeEvent ε hε α} =
          angleHaar Set.univ := by
        apply measure_congr
        filter_upwards [hω] with α hα
        have he : ω ∈ RandomBilliard.escapeEvent ε hε α := by
          by_contra hn
          exact hα ⟨hu, hn⟩
        exact propext (iff_true_intro he)
      _ = 1 := measure_univ
  · rw [if_neg hu]
    have he : {α | ω ∈ RandomBilliard.escapeEvent ε hε α} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro α hα
      exact hu (hconfine ω (0, α) hα)
    rw [he, measure_empty]

/-- Expectation/Fubini consequence of the already separate environment identity. -/
theorem averaged_probability_of_direction_average
    (μ : Measure Inclination) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε)
    (hescape : MeasurableSet {p : PoissonModel.Raw × Phase |
      Billiard.TrueEscape (RandomBilliard.environment ε hε p.1) p.2})
    (hunbounded : MeasurableSet (RandomBilliard.unboundedEvent ε hε))
    (haverage : RandomBilliard.directionAverageStatement μ ε hε) :
    RandomBilliard.averagedProbabilityStatement μ ε hε := by
  let A : Set (PoissonModel.Raw × Direction) :=
    {p | Billiard.TrueEscape (RandomBilliard.environment ε hε p.1) (0, p.2)}
  have hA : MeasurableSet A := by
    exact hescape.preimage (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hswap :
      (∫⁻ α, PoissonModel.rawLaw μ (RandomBilliard.escapeEvent ε hε α) ∂angleHaar) =
        ∫⁻ ω, angleHaar {α | ω ∈ RandomBilliard.escapeEvent ε hε α}
          ∂PoissonModel.rawLaw μ := by
    calc
      _ = ((PoissonModel.rawLaw μ).prod angleHaar) A := by
        symm
        simpa [A, RandomBilliard.escapeEvent] using
          (Measure.prod_apply_symm (μ := PoissonModel.rawLaw μ) (ν := angleHaar) hA)
      _ = _ := by
        simpa [A, RandomBilliard.escapeEvent] using
          (Measure.prod_apply (μ := PoissonModel.rawLaw μ) (ν := angleHaar) hA)
  change (∫⁻ α, PoissonModel.rawLaw μ (RandomBilliard.escapeEvent ε hε α) ∂angleHaar) = _
  rw [hswap]
  calc
    _ = ∫⁻ ω, (RandomBilliard.unboundedEvent ε hε).indicator
        (fun _ => (1 : ENNReal)) ω ∂PoissonModel.rawLaw μ := by
      apply lintegral_congr_ae
      filter_upwards [haverage] with ω hω
      simpa [Set.indicator] using hω
    _ = _ := lintegral_indicator_one hunbounded

#print axioms Q32.SMeasure.origin_bad_phase_null_of_stationary
#print axioms Q32.SMeasure.direction_average_of_phase_null
#print axioms Q32.SMeasure.averaged_probability_of_direction_average

end Q32.SMeasure
