import Q32Mathlib

open MeasureTheory

namespace Q32

/-- The negative-time average of a complex-linear isometric group orbit. -/
noncomputable def groupTimeAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] (U : ℝ → E ≃ₗᵢ[ℂ] E) (T : ℝ) (a : E) : E :=
  T⁻¹ • ∫ t in Set.Icc (0 : ℝ) T, U (-t) a

/-- For positive time, the negative-time average is an oriented integral. -/
theorem groupTimeAverage_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hcont : ∀ v : E, Continuous (fun t : ℝ => U t v))
    (T : ℝ) (hT : 0 < T) (a : E) :
    groupTimeAverage U T a = T⁻¹ • ∫ u in (-T)..0, U u a := by
  unfold groupTimeAverage
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  congr 1
  simpa only [neg_zero] using
    (intervalIntegral.integral_comp_neg (fun u : ℝ => U u a) (a := 0) (b := T))

/-- The shift identity holds for every real shift, including negative shifts. -/
theorem groupTimeAverage_shift_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (hzero : ∀ v : E, U 0 v = v)
    (hadd : ∀ s t : ℝ, ∀ v : E, U (s + t) v = U s (U t v))
    (hcont : ∀ v : E, Continuous (fun t : ℝ => U t v))
    (T : ℝ) (hT : 0 < T) (a : E) (h : ℝ) :
    U h (groupTimeAverage U T a) - groupTimeAverage U T a =
      T⁻¹ • ((∫ u in (0 : ℝ)..h, U u a) -
        (∫ u in (-T)..(h - T), U u a)) := by
  let f : ℝ → E := fun u => U u a
  have hf : ∀ x y : ℝ, IntervalIntegrable f volume x y :=
    fun x y => (hcont a).intervalIntegrable x y
  let L : E →L[ℝ] E := (U h).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hshift : U h (∫ u in (-T)..0, f u) = ∫ u in (h - T)..h, f u := by
    calc
      U h (∫ u in (-T)..0, f u) = ∫ u in (-T)..0, U h (f u) := by
        exact (L.intervalIntegral_comp_comm (hf (-T) 0)).symm
      _ = ∫ u in (-T)..0, f (h + u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        exact (hadd h u a).symm
      _ = ∫ u in (h - T)..h, f u := by
        simpa only [sub_eq_add_neg, add_zero] using
          (intervalIntegral.integral_comp_add_left f h (a := -T) (b := 0))
  change L (∫ u in (-T)..0, f u) = ∫ u in (h - T)..h, f u at hshift
  rw [groupTimeAverage_eq_intervalIntegral U hcont T hT a]
  change L (T⁻¹ • ∫ u in (-T)..0, f u) - T⁻¹ • (∫ u in (-T)..0, f u) =
    T⁻¹ • ((∫ u in (0 : ℝ)..h, f u) - (∫ u in (-T)..(h - T), f u))
  rw [L.map_smul, hshift, ← smul_sub]
  congr 1
  exact intervalIntegral.integral_interval_sub_interval_comm'
    (hf (h - T) h) (hf (-T) 0) (hf (h - T) (-T))

end Q32

#print axioms Q32.groupTimeAverage
#print axioms Q32.groupTimeAverage_eq_intervalIntegral
#print axioms Q32.groupTimeAverage_shift_sub
