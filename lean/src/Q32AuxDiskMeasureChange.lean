import Q32AuxDiskTopology
import FourierParallelFiberRotation
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set MeasureTheory
namespace Q32.FlatSurface.FourierParallel

theorem orientedRigid_measurePreserving (a : OrientedRigidMotion) :
    MeasurePreserving a.apply (volume : Measure Plane) volume := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation a.rotation
  exact (measurePreserving_add_right (volume : Measure Plane) a.translation).comp
    R.measurePreserving

theorem diskCoordinate_angleShift_measurePreserving (γ : Direction) :
    MeasurePreserving (fun θ : Direction => θ + γ) angleHaar angleHaar := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change MeasurePreserving
    (fun θ : AddCircle (2 * Real.pi) => θ + (show AddCircle (2 * Real.pi) from γ))
    AddCircle.haarAddCircle AddCircle.haarAddCircle
  exact measurePreserving_add_right _ _

/-- Direct rigid coordinate comparisons preserve the unreduced product
measure, and therefore also the matching restrictions on chart overlaps. -/
theorem auxRigid_product_measurePreserving (a : OrientedRigidMotion) :
    MeasurePreserving (fun w : Plane × Direction => (a.apply w.1, w.2 + a.angle))
      ((volume : Measure Plane).prod angleHaar) ((volume : Measure Plane).prod angleHaar) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : IsProbabilityMeasure angleHaar := by
    change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
    infer_instance
  exact (orientedRigid_measurePreserving a).prod (diskCoordinate_angleShift_measurePreserving a.angle)

/-- Glue equal local pushforwards by transporting a measurable restriction
through an injective measure-preserving coordinate motion. -/
theorem map_restrict_germ_change {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (D E : Set α) (W V : Set β)
    (f g : α → β) (hf : Measurable f) (hg : Measurable g)
    (hW : MeasurableSet W) (hV : MeasurableSet V) (hD : MeasurableSet D)
    (T : β → β) (hT : MeasurableEmbedding T) (hTν : MeasurePreserving T ν ν)
    (hVW : T ⁻¹' V = W) (hDE : f ⁻¹' W ∩ D = g ⁻¹' V ∩ E)
    (hfg : ∀ x ∈ f ⁻¹' W ∩ D, T (f x) = g x)
    (hOld : (Measure.map g (μ.restrict E)).restrict V = ν.restrict V) :
    (Measure.map f (μ.restrict D)).restrict W = ν.restrict W := by
  have hgerm : T ∘ f =ᵐ[μ.restrict (f ⁻¹' W ∩ D)] g := by
    have he : ∀ᵐ x ∂μ.restrict (f ⁻¹' W ∩ D), x ∈ f ⁻¹' W ∩ D :=
      ae_restrict_mem ((hf hW).inter hD)
    exact he.mono hfg
  apply hT.map_injective
  rw [Measure.restrict_map hf hW, Measure.restrict_restrict (hf hW),
    Measure.map_map hT.measurable hf, Measure.map_congr hgerm, hDE,
    ← Measure.restrict_restrict (hg hV), ← Measure.restrict_map hg hV, hOld]
  conv_lhs => rw [← hTν.map_eq]
  rw [Measure.restrict_map hT.measurable hV,hVW]

#print axioms map_restrict_germ_change
#print axioms auxRigid_product_measurePreserving
end Q32.FlatSurface.FourierParallel
