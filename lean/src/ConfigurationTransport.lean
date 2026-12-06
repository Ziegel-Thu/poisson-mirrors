import PoissonEventMeasurable
import ConfigurationRebox
import ProbabilityConfigurationTransport

/-!
Shared generic configuration-law and multiplicity-preserving representation
proofs for PoissonModel's actual marked counting measure. The configuration-law
proof uses finite count vectors and Giry uniqueness; re-binning uses finite
target-cell fibers. Translation and rotation instantiate these results without
postulating a measure-preserving map on labelled Raw.
-/
noncomputable section
open MeasureTheory
open scoped NNReal Classical

namespace Q32.SModel

/-- Genuine pushforward on the ambient Giry configuration space. -/
def configuration_transport (T : PoissonModel.Marked → PoissonModel.Marked)
    (ξ : MarkedConfiguration) : MarkedConfiguration := Measure.map T ξ

theorem measurable_configuration_transport
    (T : PoissonModel.Marked → PoissonModel.Marked) (hT : Measurable T) :
    Measurable (configuration_transport T) := by
  exact Measure.measurable_map T hT

/-- General μ→ν intensity transport for the ACTUAL counting-measure law.
No invertibility or boundedness of inverse images is assumed. The proof uses
finite-count vectors and uniqueness on the actual Giry configuration space. -/
theorem transport_configurationLaw
    (μ ν : Measure Inclination) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : PoissonModel.Marked → PoissonModel.Marked) (hT : Measurable T)
    (hIntensity : Measure.map T (PoissonModel.intensity μ) = PoissonModel.intensity ν) :
    Measure.map (configuration_transport T) (PoissonModel.markedPoissonLaw μ) =
      PoissonModel.markedPoissonLaw ν := by
  exact ConfigurationTransport.transport_configurationLaw μ ν T hT hIntensity

/-- Re-bin all original labelled slots into the target half-open cells. Every
multiplicity is retained by the equivalence; no probabilistic law appears. -/
theorem rebox_activeSlots
    (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : PoissonModel.Raw) :
    ∃ ω' : PoissonModel.Raw,
      ∃ e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω',
        (∀ s, PoissonModel.point ω' (e s).val = f (PoissonModel.point ω s.val)) ∧
        (∀ s, PoissonModel.mark ω' (e s).val = g (PoissonModel.mark ω s.val)) := by
  exact ConfigurationRebox.exists_rebox f g ω

/-- The if-active Dirac sum is exactly the sum over all active labelled slots,
including every repeated marked atom with its original multiplicity. -/
theorem counting_eq_sum_active (ω : PoissonModel.Raw) :
    PoissonModel.counting ω = Measure.sum
      (fun s : PoissonModel.ActiveSlot ω =>
        Measure.dirac (PoissonModel.point ω s.val, PoissonModel.mark ω s.val)) := by
  ext B hB
  rw [PoissonModel.counting, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  calc
    _ = ∑' s : PoissonModel.Slot,
        ({t : PoissonModel.Slot | PoissonModel.active ω t}.indicator
          (fun t => (Measure.dirac (PoissonModel.point ω t, PoissonModel.mark ω t)) B)) s := by
      apply tsum_congr
      intro s
      by_cases hs : PoissonModel.active ω s <;> simp [hs, Set.indicator]
    _ = _ := (tsum_subtype {s : PoissonModel.Slot | PoissonModel.active ω s}
      (fun s => (Measure.dirac (PoissonModel.point ω s, PoissonModel.mark ω s)) B)).symm

/-- Dirac-sum reindexing converts the actual labelled-slot equivalence into the
actual marked counting-measure pushforward, without discarding duplicates. -/
theorem counting_map_of_activeSlot_equiv
    (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω ω' : PoissonModel.Raw)
    (e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω')
    (hp : ∀ s, PoissonModel.point ω' (e s).val = f (PoissonModel.point ω s.val))
    (hm : ∀ s, PoissonModel.mark ω' (e s).val = g (PoissonModel.mark ω s.val)) :
    PoissonModel.counting ω' =
      Measure.map (fun p : Plane × Inclination => (f p.1, g p.2))
        (PoissonModel.counting ω) := by
  let T : PoissonModel.Marked → PoissonModel.Marked := fun p => (f p.1, g p.2)
  have hT : Measurable T :=
    (f.continuous.measurable.comp measurable_fst).prodMk
      (g.measurable.comp measurable_snd)
  rw [counting_eq_sum_active ω', counting_eq_sum_active ω,
    Measure.map_sum hT.aemeasurable]
  calc
    Measure.sum (fun s : PoissonModel.ActiveSlot ω' =>
        Measure.dirac (PoissonModel.point ω' s.val, PoissonModel.mark ω' s.val)) =
        Measure.sum (fun s : PoissonModel.ActiveSlot ω =>
          Measure.dirac (PoissonModel.point ω' (e s).val,
            PoissonModel.mark ω' (e s).val)) := by
      exact (Measure.sum_comp_equiv e _).symm
    _ = _ := by
      apply congrArg Measure.sum
      funext s
      rw [Measure.map_dirac' hT]
      congr 1
      exact Prod.ext (hp s) (hm s)

/-- Shared translation/rotation representation bridge: samplewise existence is
not a claim that the chosen Raw re-binning is measurable or probability preserving. -/
theorem rebox_marked_configuration
    (f : Plane ≃ᵢ Plane) (g : Inclination ≃ᵐ Inclination)
    (ω : PoissonModel.Raw) :
    ∃ ω' : PoissonModel.Raw,
      ∃ e : PoissonModel.ActiveSlot ω ≃ PoissonModel.ActiveSlot ω',
        (∀ s, PoissonModel.point ω' (e s).val = f (PoissonModel.point ω s.val)) ∧
        (∀ s, PoissonModel.mark ω' (e s).val = g (PoissonModel.mark ω s.val)) ∧
        PoissonModel.counting ω' =
          Measure.map (fun p : Plane × Inclination => (f p.1, g p.2))
            (PoissonModel.counting ω) := by
  obtain ⟨ω', e, hp, hm⟩ := rebox_activeSlots f g ω
  exact ⟨ω', e, hp, hm, counting_map_of_activeSlot_equiv f g ω ω' e hp hm⟩

#print axioms Q32.SModel.counting_eq_sum_active
#print axioms Q32.SModel.counting_map_of_activeSlot_equiv
#print axioms Q32.SModel.measurable_configuration_transport
#print axioms Q32.SModel.transport_configurationLaw
#print axioms Q32.SModel.rebox_marked_configuration
#print axioms Q32.SModel.activeSlot_equiv_of_counting_eq

end Q32.SModel
