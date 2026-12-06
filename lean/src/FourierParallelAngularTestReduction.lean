import ParallelAngle
import Q32BochnerLpFubini

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

/-- A spatially integrated test equation can be resolved a.e. in angle
using all the actual Fourier characters, rather than choosing angle slices
at exceptional points. -/
theorem angle_fiber_integral_zero_of_product_tests
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (Q : α × Direction → ℂ) (hQ : MemLp Q 2 (ν.prod angleHaar))
    (hzero : ∀ j : ℤ,
      (∫ p, fourier (-j) p.2 * Q p ∂(ν.prod angleHaar)) = 0) :
    (fun θ : Direction => ∫ x, Q (x, θ) ∂ν) =ᵐ[angleHaar] 0 := by
  let g (θ : Direction) := ∫ x, Q (x, θ) ∂ν
  have hg : MemLp g 2 angleHaar := memLp_two_integral_fst Q hQ
  apply angle_ae_zero_of_fourierCoeff_zero g hg
  intro j
  have hm : AEStronglyMeasurable ((fun p : α × Direction =>
      fourier (-j) p.2 * Q p)) (ν.prod angleHaar) :=
    ((fourier (-j)).continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
      hQ.aestronglyMeasurable
  have hi : Integrable (fun p : α × Direction => fourier (-j) p.2 * Q p)
      (ν.prod angleHaar) := by
    apply (hQ.integrable (by norm_num)).mono hm
    exact Eventually.of_forall fun p => by simp [norm_mul, fourier_apply]
  have hswap := integral_prod_symm (fun p : α × Direction => fourier (-j) p.2 * Q p) hi
  have hgoal : (∫ θ : Direction, fourier (-j) θ * g θ ∂angleHaar) = 0 := by
    simpa only [g, integral_const_mul, hzero j] using hswap.symm
  exact hgoal

#print axioms angle_fiber_integral_zero_of_product_tests
end Q32.FlatSurface.FourierParallel
