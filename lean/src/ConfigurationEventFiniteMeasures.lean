import PoissonModel
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Finite measures form a countably separated measurable subspace of the full
Giry space. No countable-separation claim is made for all infinite measures. -/
noncomputable section
open Set MeasureTheory MeasurableSpace
open scoped Classical ENNReal BigOperators

namespace Q32.ConfigurationEventFiniteMeasures

abbrev Marked := PoissonModel.Marked
abbrev Config := Measure Marked
abbrev FiniteConfig := {η : Config // η univ < ⊤}

theorem measurableSet_finiteConfig : MeasurableSet {η : Config | η univ < ⊤} :=
  measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const

/-- Finite intersections, including the whole space, of a countable generator. -/
def generatorTest (s : Finset ℕ) : Set Marked :=
  ⋂ n ∈ s, natGeneratingSequence Marked n

theorem measurableSet_generatorTest (s : Finset ℕ) : MeasurableSet (generatorTest s) := by
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_natGeneratingSequence n

theorem generatorTest_union (s t : Finset ℕ) :
    generatorTest (s ∪ t) = generatorTest s ∩ generatorTest t := by
  ext x
  simp [generatorTest, Finset.mem_union, or_imp, forall_and]

theorem generatorTest_piSystem : IsPiSystem (range generatorTest) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact ⟨s ∪ t, generatorTest_union s t⟩

theorem generatorTest_generates :
    (inferInstance : MeasurableSpace Marked) = generateFrom (range generatorTest) := by
  apply le_antisymm
  · rw [← generateFrom_natGeneratingSequence Marked]
    apply generateFrom_mono
    rintro _ ⟨n, rfl⟩
    exact ⟨{n}, by simp [generatorTest]⟩
  · apply generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact measurableSet_generatorTest s

def finiteEvaluations (η : FiniteConfig) : Finset ℕ → ℝ≥0∞ :=
  fun s => η.val (generatorTest s)

theorem measurable_finiteEvaluations : Measurable finiteEvaluations := by
  exact measurable_pi_iff.mpr fun s =>
    (Measure.measurable_coe (measurableSet_generatorTest s)).comp measurable_subtype_coe

theorem finiteEvaluations_injective : Function.Injective finiteEvaluations := by
  intro η ξ h
  haveI : IsFiniteMeasure η.val := ⟨η.property⟩
  haveI : IsFiniteMeasure ξ.val := ⟨ξ.property⟩
  apply Subtype.ext
  apply MeasureTheory.ext_of_generate_finite (range generatorTest)
    generatorTest_generates generatorTest_piSystem
  · rintro _ ⟨s, rfl⟩
    exact congrFun h s
  · simpa [finiteEvaluations, generatorTest] using congrFun h ∅

/-- Countable separation pulls back along a measurable injection. -/
theorem countablySeparated_of_measurable_injective
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [CountablySeparated Y] {f : X → Y} (hf : Measurable f)
    (hi : Function.Injective f) : CountablySeparated X := by
  obtain ⟨S, hSc, hSm, hS⟩ := exists_countable_separating Y MeasurableSet univ
  refine ⟨⟨(fun s => f ⁻¹' s) '' S, hSc.image _, ?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hf (hSm s hs)
  · intro x _ y _ hxy
    apply hi
    apply hS (f x) (mem_univ _) (f y) (mem_univ _)
    intro s hs
    exact hxy (f ⁻¹' s) ⟨s, hs, rfl⟩

instance finiteConfig_countablySeparated : CountablySeparated FiniteConfig :=
  countablySeparated_of_measurable_injective measurable_finiteEvaluations
    finiteEvaluations_injective

theorem measurable_restrict (B : Set Marked) (hB : MeasurableSet B) :
    Measurable (fun η : Config => η.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hB)

#print axioms Q32.ConfigurationEventFiniteMeasures.finiteEvaluations_injective
#print axioms Q32.ConfigurationEventFiniteMeasures.finiteConfig_countablySeparated
#print axioms Q32.ConfigurationEventFiniteMeasures.measurable_restrict
end Q32.ConfigurationEventFiniteMeasures
