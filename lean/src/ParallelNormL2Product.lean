import ParallelAngle

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Classical

namespace Q32.FlatSurface.ParallelNormL2Product

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Parseval bounds one actual Fourier coefficient on every measurable base
region by the actual product L² energy on precisely that region. -/
theorem product_coefficient_square_mass_bound
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (F : Y × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar))
    (j : ℤ) (g : Y → ℝ)
    (hnorm : ∀ᵐ x ∂ν, ‖fourierCoeff (fun θ : Direction => F (x, θ)) j‖ = g x)
    (B : Set Y) (hB : MeasurableSet B) :
    (∫⁻ x in B, ENNReal.ofReal (‖g x‖ ^ 2) ∂ν) ≤
      ∫⁻ p in B ×ˢ Set.univ, ENNReal.ofReal (‖F p‖ ^ 2) ∂(ν.prod angleHaar) := by
  have hsq : Integrable (fun p => ‖F p‖ ^ 2) (ν.prod angleHaar) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hfiber : ∀ᵐ x ∂ν, MemLp (fun θ : Direction => F (x, θ)) 2 angleHaar := by
    filter_upwards [hF.aestronglyMeasurable.prodMk_left
      (ν := (angleHaar : Measure Direction)),
      hsq.prod_right_ae (ν := (angleHaar : Measure Direction))] with x hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  have hbound : ∀ᵐ x ∂ν, ENNReal.ofReal (‖g x‖ ^ 2) ≤
      ∫⁻ θ : Direction, ENNReal.ofReal (‖F (x, θ)‖ ^ 2) ∂angleHaar := by
    filter_upwards [hnorm, hfiber] with x hx hxL2
    have hs := angle_fourier_sq_hasSum (fun θ : Direction => F (x, θ)) hxL2
    have hb := hs.summable.le_tsum j (fun _ _ => sq_nonneg _)
    rw [hs.tsum_eq] at hb
    have hi : Integrable (fun θ : Direction => ‖F (x, θ)‖ ^ 2) angleHaar :=
      (memLp_two_iff_integrable_sq_norm hxL2.aestronglyMeasurable).mp hxL2
    calc
      ENNReal.ofReal (‖g x‖ ^ 2) =
          ENNReal.ofReal (‖fourierCoeff (fun θ : Direction => F (x, θ)) j‖ ^ 2) := by
        rw [← hx, norm_norm]
      _ ≤ ENNReal.ofReal (∫ θ : Direction, ‖F (x, θ)‖ ^ 2 ∂angleHaar) :=
        ENNReal.ofReal_le_ofReal hb
      _ = _ := ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun θ => sq_nonneg _)
  calc
    _ ≤ ∫⁻ x in B, ∫⁻ θ : Direction, ENNReal.ofReal (‖F (x, θ)‖ ^ 2) ∂angleHaar ∂ν :=
      lintegral_mono_ae (ae_restrict_of_ae hbound)
    _ = _ := by
      rw [← Measure.restrict_prod_eq_prod_univ]
      have hmeas : AEMeasurable (fun p : Y × Direction => ENNReal.ofReal (‖F p‖ ^ 2))
          ((ν.restrict B).prod angleHaar) := by
        rw [Measure.restrict_prod_eq_prod_univ]
        exact (hF.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal.restrict
      exact (lintegral_prod _ hmeas).symm

#print axioms product_coefficient_square_mass_bound
end Q32.FlatSurface.ParallelNormL2Product
