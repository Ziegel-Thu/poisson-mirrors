import ProbabilityConfigurationUniqueness
import ProbabilityFiniteCountVectors

/-!
# Transport of the actual marked Poisson configuration law

The underlying configuration is the counting measure of the active slots, not a
separately postulated Poisson random measure.  Uniqueness of the Giry law uses
bounded-center tests, while the corresponding inverse images under a measurable
map need only have finite intensity, not bounded center.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
open Q32.PoissonModel
open Q32.ConfigurationUniqueness Q32.FiniteCountVectors

namespace Q32.ConfigurationTransport

abbrev Marked := Q32.Plane × Q32.Inclination
abbrev Config := Measure Marked

/-- Alias of the existing PoissonModel law of the actual active-slot counting
measure; no separate probability law is constructed. -/
abbrev configurationLaw (μ : Measure Inclination) : Measure Config :=
  PoissonModel.markedPoissonLaw μ

/-- Push a configuration forward along the marked point map. -/
def transport (T : Marked → Marked) (ξ : Config) : Config := Measure.map T ξ

/-- The configuration law is a probability measure for every probability mark law. -/
theorem configurationLaw_probability (μ : Measure Inclination) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (configurationLaw μ) :=
  Measure.isProbabilityMeasure_map measurable_counting.aemeasurable

/-- The pushforward operation is measurable for the Giry measurable structure. -/
theorem measurable_transport (T : Marked → Marked) (hT : Measurable T) :
    Measurable (transport T) := by
  exact Measure.measurable_map T hT

/-- A measurable bounded-center region has finite marked intensity. -/
theorem intensity_ne_top_of_boundedCenter (μ : Measure Inclination)
    [IsProbabilityMeasure μ] (B : Set Marked) (hB : BoundedCenter B) :
    intensity μ B ≠ ⊤ := by
  obtain ⟨n, hn⟩ := hB
  have hsubset : B ⊆ Metric.closedBall (0 : Plane) (n : ℝ) ×ˢ Set.univ := by
    intro p hp
    have h := hn hp
    simpa [centerWindow, Metric.mem_closedBall, dist_zero_right] using h
  apply ne_top_of_le_ne_top (b := intensity μ (Metric.closedBall (0 : Plane) (n : ℝ) ×ˢ Set.univ))
    ?_ (measure_mono hsubset)
  rw [intensity, Measure.prod_prod, measure_univ, mul_one]
  exact measure_closedBall_lt_top.ne

/-- Nonempty membership atoms commute exactly with taking inverse images. -/
theorem memberAtom_preimage {n : ℕ} (T : Marked → Marked)
    (B : Fin n → Set Marked) (J : AtomIndex n) :
    memberAtom (fun i => T ⁻¹' B i) J = T ⁻¹' memberAtom B J := by
  ext x
  rfl

/-- Atom intensities are transported as well, including empty geometric atoms. -/
theorem memberAtom_intensity_preimage {n : ℕ} (μ ν : Measure Inclination)
    (T : Marked → Marked) (hT : Measurable T)
    (hIntensity : Measure.map T (intensity μ) = intensity ν)
    (B : Fin n → Set Marked) (hB : ∀ i, MeasurableSet (B i))
    (J : AtomIndex n) :
    intensity μ (memberAtom (fun i => T ⁻¹' B i) J) =
      intensity ν (memberAtom B J) := by
  rw [memberAtom_preimage, ← Measure.map_apply hT (measurableSet_memberAtom B hB J),
    hIntensity]

/-- Actual ENNReal-valued counting-measure vectors have the same law when
corresponding atom intensities agree. The sets may overlap. -/
theorem countingMeasureVector_law_eq_of_atom_intensity_eq {n : ℕ}
    (μ ν : Measure Inclination) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B C : Fin n → Set Marked)
    (hB : ∀ i, MeasurableSet (B i)) (hC : ∀ i, MeasurableSet (C i))
    (hfinB : ∀ i, intensity μ (B i) ≠ ⊤) (hfinC : ∀ i, intensity ν (C i) ≠ ⊤)
    (h : ∀ J : AtomIndex n, intensity μ (memberAtom B J) = intensity ν (memberAtom C J)) :
    Measure.map (fun ω => fun i => counting ω (B i)) (rawLaw μ) =
      Measure.map (fun ω => fun i => counting ω (C i)) (rawLaw ν) := by
  rw [countingMeasureVector_law μ B hB hfinB, countingMeasureVector_law ν C hC hfinC,
    countVector_law_eq_of_atom_intensity_eq μ ν B C hB hC hfinB hfinC h]

/-- Intensity-preserving measurable maps transport the actual configuration law.
Neither invertibility nor boundedness of inverse images is required. -/
theorem transport_configurationLaw
    (μ ν : Measure Inclination) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Marked → Marked) (hT : Measurable T)
    (hIntensity : Measure.map T (intensity μ) = intensity ν) :
    Measure.map (transport T) (configurationLaw μ) = configurationLaw ν := by
  letI : IsProbabilityMeasure (configurationLaw μ) := configurationLaw_probability μ
  letI : IsProbabilityMeasure (configurationLaw ν) := configurationLaw_probability ν
  letI : IsProbabilityMeasure (Measure.map (transport T) (configurationLaw μ)) :=
    Measure.isProbabilityMeasure_map (measurable_transport T hT).aemeasurable
  apply law_eq_of_bounded_evaluation_vectors
  intro n B hB hbB
  let C : Fin n → Set Marked := fun i => T ⁻¹' B i
  have hC : ∀ i, MeasurableSet (C i) := fun i => hT (hB i)
  have hfB : ∀ i, intensity ν (B i) ≠ ⊤ :=
    fun i => intensity_ne_top_of_boundedCenter ν (B i) (hbB i)
  have hfC : ∀ i, intensity μ (C i) ≠ ⊤ := by
    intro i
    have he : intensity μ (C i) = intensity ν (B i) := by
      rw [← Measure.map_apply hT (hB i), hIntensity]
    rw [he]
    exact hfB i
  have hv := countingMeasureVector_law_eq_of_atom_intensity_eq μ ν C B hC hB hfC hfB
    (fun J => memberAtom_intensity_preimage μ ν T hT hIntensity B hB J)
  have heval : Measurable (fun ξ : Config => fun i => ξ (B i)) :=
    measurable_pi_iff.mpr (fun i => Measure.measurable_coe (hB i))
  rw [Measure.map_map heval (measurable_transport T hT)]
  unfold configurationLaw PoissonModel.markedPoissonLaw
  rw [Measure.map_map (heval.comp (measurable_transport T hT)) measurable_counting,
    Measure.map_map heval measurable_counting]
  convert hv using 1
  · congr 1
    funext ω i
    exact Measure.map_apply hT (hB i)
  · rfl

#print axioms configurationLaw_probability
#print axioms measurable_transport
#print axioms intensity_ne_top_of_boundedCenter
#print axioms memberAtom_preimage
#print axioms memberAtom_intensity_preimage
#print axioms countingMeasureVector_law_eq_of_atom_intensity_eq
#print axioms transport_configurationLaw

end Q32.ConfigurationTransport
