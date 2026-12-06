import FlatSurfaceDefs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Selected, explicitly recompiled planar convolution facts from the read-only
reference ../lean/src. No old geometry, random model, or analytic conclusion is
imported. The functions below use the actual planar Lebesgue measure. -/

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Pointwise Topology

namespace Q32.FlatSurface.ParallelWeakLocal

/-- A fixed radial bump, from Mathlib's explicit inner-product-space bump base. -/
noncomputable def planeBump (z : ℂ) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℂ).toFun 2 ((2 : ℝ) • z)

theorem planeBump_nonneg (z : ℂ) : 0 ≤ planeBump z :=
  ((ContDiffBumpBase.ofInnerProductSpace ℂ).mem_Icc 2 ((2 : ℝ) • z)).1

theorem planeBump_smooth : ContDiff ℝ ∞ planeBump := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hbase := (ContDiffBumpBase.ofInnerProductSpace ℂ).smooth.contDiffAt
    (show Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℂ) ∈ 𝓝 ((2 : ℝ), (2 : ℝ) • z) from
      prod_mem_nhds (Ioi_mem_nhds (by norm_num)) univ_mem)
  have hg : ContDiffAt ℝ ∞ (fun x : ℂ => ((2 : ℝ), (2 : ℝ) • x)) z := by fun_prop
  have hcomp : ContDiffAt ℝ ∞
      ((Function.uncurry (ContDiffBumpBase.ofInnerProductSpace ℂ).toFun) ∘
        (fun x : ℂ => ((2 : ℝ), (2 : ℝ) • x))) z := hbase.comp z hg
  exact hcomp

theorem planeBump_radial (z w : ℂ) (h : ‖z‖ = ‖w‖) : planeBump z = planeBump w := by
  simp only [planeBump, ContDiffBumpBase.ofInnerProductSpace, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), h]

theorem planeBump_support : Function.support planeBump = Metric.ball (0 : ℂ) 1 := by
  have hb := (ContDiffBumpBase.ofInnerProductSpace ℂ).support 2 (by norm_num)
  ext z
  change (2 : ℝ) • z ∈ Function.support ((ContDiffBumpBase.ofInnerProductSpace ℂ).toFun 2) ↔
    z ∈ Metric.ball (0 : ℂ) 1
  rw [hb]
  simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  constructor <;> intro h <;> linarith

theorem planeBump_tsupport : tsupport planeBump = Metric.closedBall (0 : ℂ) 1 := by
  rw [tsupport, planeBump_support, closure_ball _ (by norm_num)]

theorem planeBump_compact : HasCompactSupport planeBump := by
  rw [HasCompactSupport, planeBump_tsupport]
  exact isCompact_closedBall _ _

theorem planeBump_integrable : Integrable planeBump :=
  planeBump_smooth.continuous.integrable_of_hasCompactSupport planeBump_compact

theorem planeBump_integral_pos : 0 < ∫ z : ℂ, planeBump z := by
  apply planeBump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    planeBump_compact planeBump_nonneg (x := 0)
  have h := (ContDiffBumpBase.ofInnerProductSpace ℂ).eq_one 2 (by norm_num) (0 : ℂ) (by simp)
  have heq : planeBump 0 = 1 := by simpa [planeBump] using h
  simp [heq]

/-- Normalize the explicit radial bump by its strictly positive planar volume integral. -/
noncomputable def planeKernel : ℂ → ℝ := fun z => planeBump z / ∫ w : ℂ, planeBump w

theorem planeKernel_nonneg (z : ℂ) : 0 ≤ planeKernel z :=
  div_nonneg (planeBump_nonneg z) planeBump_integral_pos.le

theorem planeKernel_smooth : ContDiff ℝ ∞ planeKernel := planeBump_smooth.div_const _

theorem planeKernel_radial (z w : ℂ) (h : ‖z‖ = ‖w‖) : planeKernel z = planeKernel w := by
  simp only [planeKernel, planeBump_radial z w h]

theorem planeKernel_tsupport : tsupport planeKernel ⊆ Metric.closedBall (0 : ℂ) 1 := by
  rw [← planeBump_tsupport]
  apply closure_mono
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h
  exact hx (by simp [planeKernel, h])

theorem planeKernel_hasCompactSupport : HasCompactSupport planeKernel := by
  exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _) planeKernel_tsupport

theorem planeKernel_integrable : Integrable planeKernel :=
  planeKernel_smooth.continuous.integrable_of_hasCompactSupport planeKernel_hasCompactSupport

theorem planeKernel_integral : (∫ z : ℂ, planeKernel z) = 1 := by
  simp [planeKernel, integral_div, planeBump_integral_pos.ne']

noncomputable def planeKernelScaled (δ : ℝ) (z : ℂ) : ℝ :=
  (δ⁻¹) ^ 2 * planeKernel (δ⁻¹ • z)

theorem planeKernelScaled_nonneg (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    0 ≤ planeKernelScaled δ z := by
  exact mul_nonneg (sq_nonneg _) (planeKernel_nonneg _)

theorem planeKernelScaled_smooth (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (planeKernelScaled δ) := by
  have hg : ContDiff ℝ ∞ (fun z : ℂ => δ⁻¹ • z) := by fun_prop
  exact contDiff_const.mul (planeKernel_smooth.comp hg)

theorem planeKernelScaled_tsupport (δ : ℝ) (hδ : 0 < δ) :
    tsupport (planeKernelScaled δ) ⊆ Metric.closedBall (0 : ℂ) δ := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hz' : δ⁻¹ • z ∈ tsupport planeKernel := by
    apply subset_tsupport
    intro hk
    apply hz
    change (δ⁻¹) ^ 2 * planeKernel (δ⁻¹ • z) = 0
    rw [hk, mul_zero]
  have hk := planeKernel_tsupport hz'
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hδ] at hk ⊢
  have hh := mul_le_mul_of_nonneg_left hk hδ.le
  simpa [← mul_assoc, hδ.ne'] using hh

theorem planeKernelScaled_hasCompactSupport (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (planeKernelScaled δ) := by
  exact (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset (isClosed_tsupport _)
    (planeKernelScaled_tsupport δ hδ)

theorem planeKernelScaled_integrable (δ : ℝ) (hδ : 0 < δ) :
    Integrable (planeKernelScaled δ) :=
  (planeKernelScaled_smooth δ hδ).continuous.integrable_of_hasCompactSupport
    (planeKernelScaled_hasCompactSupport δ hδ)

theorem planeKernelScaled_integral (δ : ℝ) (hδ : 0 < δ) :
    (∫ z : ℂ, planeKernelScaled δ z) = 1 := by
  simp only [planeKernelScaled, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume planeKernel hδ.le,
    Complex.finrank_real_complex, smul_eq_mul, planeKernel_integral, mul_one, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')]


end Q32.FlatSurface.ParallelWeakLocal
