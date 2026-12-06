import RotationGeometry

/-! Rotation-specific part of configuration invariance. The general marked
Poisson configuration transport theorem is a shared foundation obligation,
passed explicitly below until its canonical shared module is available.
No conditional theorem in this file asserts that that obligation is discharged.
-/
noncomputable section
open MeasureTheory
namespace Q32.RotationLaw
open RotationGeometry

local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- The unoriented part of a rigid rotation as a genuine measurable equivalence. -/
def inclinationRotation (γ : Direction) : Inclination ≃ᵐ Inclination :=
  MeasurableEquiv.addRight (Billiard.directionInclination γ)

/-- Simultaneous center/mark rotation as an equivalence on the marked space. -/
def markedRotationEquiv (γ : Direction) : PoissonModel.Marked ≃ᵐ PoissonModel.Marked :=
  (planeRotation γ).toMeasurableEquiv.prodCongr (inclinationRotation γ)

@[simp] theorem markedRotationEquiv_apply (γ : Direction) (p : PoissonModel.Marked) :
    markedRotationEquiv γ p = markedRotation γ p := rfl

/-- These equalities hold for every ambient measure, not only actual Poisson
configurations. In particular, representability can later be transported back. -/
theorem configurationRotation_add (α γ : Direction) (ξ : Measure PoissonModel.Marked) :
    configurationRotation (α + γ) ξ =
      configurationRotation α (configurationRotation γ ξ) := by
  unfold configurationRotation
  rw [Measure.map_map (measurable_markedRotation α) (measurable_markedRotation γ)]
  congr 1
  funext p
  exact markedRotation_add α γ p

@[simp] theorem configurationRotation_zero (ξ : Measure PoissonModel.Marked) :
    configurationRotation 0 ξ = ξ := by
  have hf : markedRotation 0 = id := by funext p; exact markedRotation_zero p
  simp only [configurationRotation, hf, Measure.map_id]

@[simp] theorem configurationRotation_neg_apply (γ : Direction)
    (ξ : Measure PoissonModel.Marked) :
    configurationRotation (-γ) (configurationRotation γ ξ) = ξ := by
  rw [← configurationRotation_add, neg_add_cancel, configurationRotation_zero]

/-- Haar probability on unoriented inclinations is invariant under mark addition. -/
theorem uniformInclination_add_preserving (a : Inclination) :
    MeasurePreserving (fun b : Inclination => b + a)
      uniformInclination uniformInclination := by
  change MeasurePreserving (fun b : AddCircle Real.pi => b + a)
    (AddCircle.haarAddCircle (T := Real.pi)) (AddCircle.haarAddCircle (T := Real.pi))
  exact measurePreserving_add_right _ a

/-- The actual uniform marked intensity is preserved by simultaneous center and
unoriented-mark rotation. This alone is not yet a configuration-law theorem. -/
theorem map_markedRotation_uniform_intensity (γ : Direction) :
    Measure.map (markedRotation γ) (PoissonModel.intensity uniformInclination) =
      PoissonModel.intensity uniformInclination := by
  have hplane : Measure.map (fun z : Plane => Billiard.velocity γ * z)
      (volume : Measure Plane) = volume :=
    (planeRotation γ).measurePreserving.map_eq
  have hmark := (uniformInclination_add_preserving (Billiard.directionInclination γ)).map_eq
  have h := Measure.map_prod_map (volume : Measure Plane) uniformInclination
    (measurable_const.mul measurable_id :
      Measurable (fun z : Plane => Billiard.velocity γ * z))
    (measurable_id.add measurable_const :
      Measurable (fun a : Inclination => a + Billiard.directionInclination γ))
  change (Measure.map (fun z : Plane => Billiard.velocity γ * z)
      (volume : Measure Plane)).prod
      (Measure.map (fun a : Inclination => a + Billiard.directionInclination γ)
        uniformInclination) =
      Measure.map (markedRotation γ) (PoissonModel.intensity uniformInclination) at h
  rw [hplane, hmark] at h
  exact h.symm

/-- Rotation law assembly from the shared general intensity-transport theorem.
The explicit condition is NOT the fixed-direction escape conclusion. -/
theorem uniform_configuration_rotation_invariant
    (htransport : ∀ (T : PoissonModel.Marked → PoissonModel.Marked), Measurable T →
      Measure.map T (PoissonModel.intensity uniformInclination) =
        PoissonModel.intensity uniformInclination →
      Measure.map (fun ξ : Measure PoissonModel.Marked => Measure.map T ξ)
        (PoissonModel.markedPoissonLaw uniformInclination) =
        PoissonModel.markedPoissonLaw uniformInclination)
    (γ : Direction) :
    MeasurePreserving (configurationRotation γ)
      (PoissonModel.markedPoissonLaw uniformInclination)
      (PoissonModel.markedPoissonLaw uniformInclination) := by
  exact ⟨measurable_configurationRotation γ,
    htransport (markedRotation γ) (measurable_markedRotation γ)
      (map_markedRotation_uniform_intensity γ)⟩

#print axioms Q32.RotationLaw.configurationRotation_neg_apply
#print axioms Q32.RotationLaw.map_markedRotation_uniform_intensity
#print axioms Q32.RotationLaw.uniform_configuration_rotation_invariant
end Q32.RotationLaw
