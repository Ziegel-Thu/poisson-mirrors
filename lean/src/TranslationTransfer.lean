import ConfigurationTransport
import PoissonEventMeasurable
import TranslationGeometry

/-! Paper §4: actual configuration-law stationarity and full-ambient covariance
of the canonical bad event. Translation leaves the arbitrary inclination law
unchanged; no uniform-mark hypothesis and no Raw-space invariance are used. -/
noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.TranslationTransfer
open TranslationGeometry

/-- The homogeneous marked intensity is invariant under center translation for
every inclination probability law. -/
theorem map_markedTranslation_intensity
    (μ : Measure Inclination) [IsProbabilityMeasure μ] (a : Plane) :
    Measure.map (markedTranslation a) (PoissonModel.intensity μ) =
      PoissonModel.intensity μ := by
  have hplane : Measure.map (fun x : Plane => x + a) (volume : Measure Plane) = volume :=
    (measurePreserving_add_right (volume : Measure Plane) a).map_eq
  have h := Measure.map_prod_map (volume : Measure Plane) μ
    (measurable_id.add measurable_const : Measurable (fun x : Plane => x + a))
    (measurable_id : Measurable (id : Inclination → Inclination))
  change (Measure.map (fun x : Plane => x + a) (volume : Measure Plane)).prod
      (Measure.map id μ) = Measure.map (markedTranslation a) (PoissonModel.intensity μ) at h
  rw [hplane, Measure.map_id] at h
  exact h.symm

/-- Instantiate the shared actual Poisson configuration-law theorem. -/
theorem configuration_translation_preserving
    (μ : Measure Inclination) [IsProbabilityMeasure μ] (a : Plane) :
    MeasurePreserving (configurationTranslation a)
      (PoissonModel.markedPoissonLaw μ) (PoissonModel.markedPoissonLaw μ) := by
  exact ⟨measurable_configurationTranslation a,
    SModel.transport_configurationLaw μ μ (markedTranslation a)
      (measurable_markedTranslation a) (map_markedTranslation_intensity μ a)⟩

/-- Existence of a translated Raw representative is supplied by actual reboxing;
the choice of this representative is not asserted measurable or law preserving. -/
theorem translated_representative (ε : ℝ) (hε : 0 < ε)
    (a : Plane) (ω : PoissonModel.Raw) :
    ∃ ω' : PoissonModel.Raw,
      PoissonModel.counting ω' = configurationTranslation a (PoissonModel.counting ω) ∧
      Nonempty (MirrorTranslation (RandomBilliard.environment ε hε ω)
        (RandomBilliard.environment ε hε ω') a) := by
  obtain ⟨ω', e, hp, hm, hcount⟩ := SModel.rebox_marked_configuration
    (planeTranslation a) (MeasurableEquiv.refl Inclination) ω
  exact ⟨ω', hcount, ⟨mirrorTranslation_of_slot_transport ε hε ω ω' a e hp hm⟩⟩

/-- Pure logical representative transport on every ambient measure. The inverse
translation handles configurations with no representative as well. -/
theorem represented_phase_translate_iff (ε : ℝ) (hε : 0 < ε)
    (P : PoissonModel.Raw → Phase → Prop)
    (hcov : ∀ (ω ω' : PoissonModel.Raw) (a : Plane),
      MirrorTranslation (RandomBilliard.environment ε hε ω)
        (RandomBilliard.environment ε hε ω') a → ∀ z : Phase,
      (P ω' (translatePhase a z) ↔ P ω z))
    (η : SModel.MarkedConfiguration) (a : Plane) (z : Phase) :
    (∃ ω, PoissonModel.counting ω = configurationTranslation a η ∧
      P ω (translatePhase a z)) ↔
    (∃ ω, PoissonModel.counting ω = η ∧ P ω z) := by
  constructor
  · rintro ⟨ω', hcount, hp⟩
    obtain ⟨ω, hcount', ⟨htrans⟩⟩ := translated_representative ε hε (-a) ω'
    refine ⟨ω, ?_, ?_⟩
    · rw [hcount', hcount, configurationTranslation_neg_apply]
    · simpa only [translatePhase_neg_apply] using
        (hcov ω' ω (-a) htrans (translatePhase a z)).mpr hp
  · rintro ⟨ω, hcount, hp⟩
    obtain ⟨ω', hcount', ⟨htrans⟩⟩ := translated_representative ε hε a ω
    refine ⟨ω', ?_, (hcov ω ω' a htrans z).mpr hp⟩
    rw [hcount', hcount]

theorem configuration_escape_translate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (a : Plane) (z : Phase) :
    SModel.configurationEscape ε hε (configurationTranslation a η) (translatePhase a z) ↔
      SModel.configurationEscape ε hε η z := by
  exact represented_phase_translate_iff ε hε
    (fun ω z => Billiard.TrueEscape (RandomBilliard.environment ε hε ω) z)
    (fun ω ω' a h z => trueEscape_translate_iff
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') a h z)
    η a z

theorem configuration_unbounded_translate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (a x : Plane) :
    SModel.configurationUnbounded ε hε (configurationTranslation a η) (x + a) ↔
      SModel.configurationUnbounded ε hε η x := by
  exact represented_phase_translate_iff ε hε
    (fun ω z => InUnboundedComponent (RandomBilliard.environment ε hε ω) z.1)
    (fun ω ω' a h z => unbounded_translate
      (RandomBilliard.environment ε hε ω) (RandomBilliard.environment ε hε ω') a h z.1)
    η a (x, 0)

theorem configuration_bad_translate (ε : ℝ) (hε : 0 < ε)
    (η : SModel.MarkedConfiguration) (a : Plane) (z : Phase) :
    SModel.configurationBad ε hε (configurationTranslation a η) (translatePhase a z) ↔
      SModel.configurationBad ε hε η z := by
  exact and_congr (configuration_unbounded_translate ε hε η a z.1)
    (not_congr (configuration_escape_translate ε hε η a z))

/-- The actual canonical bad-event covariance and actual configuration law give
stationarity. This is not an assumption about labelled sampling coordinates. -/
theorem bad_probability_stationary (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 < ε) (x : Plane) (α : Direction) :
    PoissonModel.rawLaw μ {ω | RandomBilliard.badPhase ε hε ω (x, α)} =
      PoissonModel.rawLaw μ (RandomBilliard.badEvent ε hε α) := by
  let B : Phase → Set SModel.MarkedConfiguration :=
    fun z => {η | SModel.configurationBad ε hε η z}
  have hB (z : Phase) : MeasurableSet (B z) :=
    (SModel.configuration_bad_measurable ε hε).preimage
      (measurable_id.prodMk measurable_const)
  have hpush (z : Phase) :
      PoissonModel.markedPoissonLaw μ (B z) =
        PoissonModel.rawLaw μ {ω | RandomBilliard.badPhase ε hε ω z} := by
    rw [PoissonModel.markedPoissonLaw,
      Measure.map_apply PoissonModel.measurable_counting (hB z)]
    congr 1
    ext ω
    exact SModel.bad_configuration_pullback ε hε ω z
  have hcov : configurationTranslation x ⁻¹' B (x, α) = B (0, α) := by
    ext η
    change SModel.configurationBad ε hε (configurationTranslation x η) (x, α) ↔
      SModel.configurationBad ε hε η (0, α)
    simpa only [translatePhase, zero_add] using
      configuration_bad_translate ε hε η x (0, α)
  calc
    _ = PoissonModel.markedPoissonLaw μ (B (x, α)) := (hpush (x, α)).symm
    _ = PoissonModel.markedPoissonLaw μ (configurationTranslation x ⁻¹' B (x, α)) :=
      ((configuration_translation_preserving μ x).measure_preimage
        (hB (x, α)).nullMeasurableSet).symm
    _ = PoissonModel.markedPoissonLaw μ (B (0, α)) := congrArg _ hcov
    _ = _ := hpush (0, α)

#print axioms map_markedTranslation_intensity
#print axioms translated_representative
#print axioms configuration_bad_translate
#print axioms configuration_translation_preserving
#print axioms bad_probability_stationary

end Q32.TranslationTransfer
