import FlatSurfaceDefs

/-! Actual Fourier analysis on `Direction = Real.Angle`, with its prescribed
probability-normalized Haar measure. All coefficients remain the genuine
angular integrals; the complete basis is Mathlib's actual circle Fourier basis. -/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- Parseval with its summability conclusion for any actual L² representative. -/
theorem angle_fourier_sq_hasSum (g : Direction → ℂ) (hg : MemLp g 2 angleHaar) :
    HasSum (fun j : ℤ => ‖fourierCoeff g j‖ ^ 2)
      (∫ θ, ‖g θ‖ ^ 2 ∂angleHaar) := by
  have hs := hasSum_sq_fourierCoeff (hg.toLp g)
  have hc := fourierCoeff_congr_ae hg.coeFn_toLp
  have hs' : HasSum (fun j : ℤ => ‖fourierCoeff g j‖ ^ 2)
      (∫ θ : Direction, ‖(hg.toLp g) θ‖ ^ 2 ∂angleHaar) :=
    hs.congr_fun (fun j => congrArg (fun c : ℂ => ‖c‖ ^ 2) (congrFun hc j).symm)
  have hi : (∫ θ : Direction, ‖(hg.toLp g) θ‖ ^ 2 ∂angleHaar) =
      ∫ θ, ‖g θ‖ ^ 2 ∂angleHaar := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with θ hθ
    rw [hθ]
  exact hi ▸ hs'

/-- Vanishing of every actual angular Fourier integral forces an actual L²
representative to vanish almost everywhere. -/
theorem angle_ae_zero_of_fourierCoeff_zero (g : Direction → ℂ)
    (hg : MemLp g 2 angleHaar) (hcoeff : ∀ j : ℤ, fourierCoeff g j = 0) :
    g =ᵐ[angleHaar] 0 := by
  have hc : ∀ j : ℤ, fourierCoeff (hg.toLp g) j = 0 := by
    intro j
    exact (congrFun (fourierCoeff_congr_ae hg.coeFn_toLp) j).trans (hcoeff j)
  have hz : hg.toLp g = 0 := by
    have hs := hasSum_fourier_series_L2 (hg.toLp g)
    have hs0 : HasSum (fun _ : ℤ => (0 : Lp ℂ 2 angleHaar)) (hg.toLp g) :=
      hs.congr_fun (fun j => ((congrArg (fun c : ℂ => c • fourierLp 2 j) (hc j)).trans
        (zero_smul ℂ _)).symm)
    exact hs0.unique hasSum_zero
  have hzero : (hg.toLp g : Direction → ℂ) =ᵐ[angleHaar] 0 := by
    rw [hz]
    exact Lp.coeFn_zero ℂ 2 angleHaar
  exact hg.coeFn_toLp.symm.trans hzero

/-- Fubini supplies genuine L² angular fibers almost everywhere. -/
theorem parallel_ae_memLp_angle_sections (ν : Measure Plane) [SigmaFinite ν]
    (F : Plane × Direction → ℂ) (hF : MemLp F 2 (ν.prod angleHaar)) :
    ∀ᵐ x ∂ν, MemLp (fun θ : Direction => F (x, θ)) 2 angleHaar := by
  have hs : Integrable (fun p => ‖F p‖ ^ 2) (ν.prod angleHaar) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  filter_upwards [hF.aestronglyMeasurable.prodMk_left (ν := (angleHaar : Measure Direction)),
    hs.prod_right_ae (ν := (angleHaar : Measure Direction))] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-- Parameter measurability of the actual angular coefficient integral. -/
theorem parallel_aestronglyMeasurable_localFourierCoeff (ν : Measure Plane)
    (F : Plane × Direction → ℂ) (hF : AEStronglyMeasurable F (ν.prod angleHaar)) (j : ℤ) :
    AEStronglyMeasurable (localFourierCoeff F j) ν := by
  have hk : AEStronglyMeasurable (fun p : Plane × Direction => fourier (-j) p.2 * F p)
      (ν.prod angleHaar) :=
    (((fourier (-j)).continuous.measurable.comp measurable_snd).aestronglyMeasurable).mul hF
  exact hk.integral_prod_right' (ν := (angleHaar : Measure Direction))

#print axioms angle_fourier_sq_hasSum
#print axioms angle_ae_zero_of_fourierCoeff_zero
#print axioms parallel_ae_memLp_angle_sections
#print axioms parallel_aestronglyMeasurable_localFourierCoeff
end Q32.FlatSurface
