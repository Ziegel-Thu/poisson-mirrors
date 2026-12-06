import AnalysisLimitsAverageShift
import Q32Mathlib

open MeasureTheory

namespace Q32

/-- The strong generator domain is the genuine real differentiability domain. -/
def strongGeneratorDom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] (U : ℝ → E ≃ₗᵢ[ℂ] E) : Set E :=
  {v | DifferentiableAt ℝ (fun t : ℝ => U t v) 0}

/-- The strong generator is the real derivative of the orbit at zero. -/
noncomputable def strongGenerator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] (U : ℝ → E ≃ₗᵢ[ℂ] E) (v : strongGeneratorDom U) : E :=
  deriv (fun t : ℝ => U t (v : E)) 0

/-- Two oriented upper-limit integrals have the expected two-sided derivative. -/
theorem continuous_intervalIntegral_sub_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f) (T : ℝ) :
    HasDerivAt (fun h : ℝ => (∫ u in (0 : ℝ)..h, f u) -
      (∫ u in (-T)..(h - T), f u)) (f 0 - f (-T)) 0 := by
  have h₁ : HasDerivAt (fun h : ℝ => ∫ u in (0 : ℝ)..h, f u) (f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h₂ : HasDerivAt (fun h : ℝ => ∫ u in (-T)..(h - T), f u) (f (-T)) 0 := by
    have hbase : HasDerivAt (fun x : ℝ => ∫ u in (-T)..x, f u) (f (-T)) (-T) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hinner : HasDerivAt (fun h : ℝ => h - T) (1 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).sub_const T
    simpa only [Function.comp_def, one_smul] using
      hbase.scomp_of_eq 0 hinner (by simp)
  exact h₁.sub h₂

/-- The same FTC result with a constant real scalar. -/
theorem continuous_intervalIntegral_sub_smul_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f) (T c : ℝ) :
    HasDerivAt (fun h : ℝ => c • ((∫ u in (0 : ℝ)..h, f u) -
      (∫ u in (-T)..(h - T), f u))) (c • (f 0 - f (-T))) 0 := by
  exact (continuous_intervalIntegral_sub_hasDerivAt_zero f hf T).const_smul c

/-- Adding back a constant preserves a derivative without a regularity assumption. -/
theorem hasDerivAt_of_sub_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b : E} {x : ℝ}
    (h : HasDerivAt (fun t => g t - a) b x) : HasDerivAt g b x := by
  simpa only [sub_add_cancel] using h.add_const a

/-- The negative-time average has the claimed two-sided strong orbit derivative. -/
theorem groupTimeAverage_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hzero : ∀ v : E, U 0 v = v)
    (hadd : ∀ s t : ℝ, ∀ v : E, U (s + t) v = U s (U t v))
    (hcont : ∀ v : E, Continuous (fun t : ℝ => U t v))
    (T : ℝ) (hT : 0 < T) (a : E) :
    HasDerivAt (fun h : ℝ => U h (groupTimeAverage U T a))
      (T⁻¹ • (a - U (-T) a)) 0 := by
  have H := continuous_intervalIntegral_sub_smul_hasDerivAt_zero
    (fun t => U t a) (hcont a) T T⁻¹
  have H' : HasDerivAt (fun h : ℝ => U h (groupTimeAverage U T a) -
      groupTimeAverage U T a) (T⁻¹ • (a - U (-T) a)) 0 := by
    have heq : (fun h : ℝ => U h (groupTimeAverage U T a) -
        groupTimeAverage U T a) =
        (fun h : ℝ => T⁻¹ • ((∫ u in (0 : ℝ)..h, U u a) -
          (∫ u in (-T)..(h - T), U u a))) :=
      funext (fun h => groupTimeAverage_shift_sub U hzero hadd hcont T hT a h)
    rw [heq]
    simpa only [hzero] using H
  exact hasDerivAt_of_sub_const H'

/-- Every such time average belongs to the true strong generator domain. -/
theorem groupTimeAverage_mem_generatorDom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hzero : ∀ v : E, U 0 v = v)
    (hadd : ∀ s t : ℝ, ∀ v : E, U (s + t) v = U s (U t v))
    (hcont : ∀ v : E, Continuous (fun t : ℝ => U t v))
    (T : ℝ) (hT : 0 < T) (a : E) :
    groupTimeAverage U T a ∈ strongGeneratorDom U :=
  (groupTimeAverage_hasDerivAt U hzero hadd hcont T hT a).differentiableAt

/-- On that domain the generator is the normalized difference of endpoints. -/
theorem strongGenerator_groupTimeAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hzero : ∀ v : E, U 0 v = v)
    (hadd : ∀ s t : ℝ, ∀ v : E, U (s + t) v = U s (U t v))
    (hcont : ∀ v : E, Continuous (fun t : ℝ => U t v))
    (T : ℝ) (hT : 0 < T) (a : E)
    (hdom : groupTimeAverage U T a ∈ strongGeneratorDom U) :
    strongGenerator U ⟨groupTimeAverage U T a, hdom⟩ =
      T⁻¹ • (a - U (-T) a) :=
  (groupTimeAverage_hasDerivAt U hzero hadd hcont T hT a).deriv

section ScalarCompatibility
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
noncomputable example : NormedSpace ℝ (Lp ℂ 2 μ) := inferInstance
example : IsScalarTower ℝ ℂ (Lp ℂ 2 μ) := inferInstance
example (U : ℝ → Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (t r : ℝ) (v : Lp ℂ 2 μ) : U t (r • v) = r • U t v := by
  let L : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ := (U t).toLinearEquiv.toLinearMap.restrictScalars ℝ
  exact L.map_smul r v
end ScalarCompatibility

end Q32

#print axioms Q32.strongGeneratorDom
#print axioms Q32.strongGenerator
#print axioms Q32.continuous_intervalIntegral_sub_hasDerivAt_zero
#print axioms Q32.continuous_intervalIntegral_sub_smul_hasDerivAt_zero
#print axioms Q32.hasDerivAt_of_sub_const
#print axioms Q32.groupTimeAverage_hasDerivAt
#print axioms Q32.groupTimeAverage_mem_generatorDom
#print axioms Q32.strongGenerator_groupTimeAverage
