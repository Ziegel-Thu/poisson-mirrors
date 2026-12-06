import Q32CoefficientTubeGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology
namespace Q32.FlatSurface.FourierParallel

/-- A single C∞ profile, flat on both sides, with a globally uniform
Lipschitz constant. The constancy at the edges is not just an AE fact. -/
theorem q32_transition_lipschitz : ∃ C : ℝ≥0, LipschitzWith C Real.smoothTransition := by
  let d := deriv Real.smoothTransition
  have hd : Continuous d :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hd.norm).bddAbove
  refine ⟨⟨max M 0,le_max_right _ _⟩,
    lipschitzWith_of_nnnorm_deriv_le
      (Real.smoothTransition.contDiff.differentiable (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) ?_⟩
  intro x
  change ‖d x‖ ≤ max M 0
  by_cases hI : x ∈ Icc (0 : ℝ) 1
  · exact (hM ⟨x,hI,rfl⟩).trans (le_max_left _ _)
  · have hz : d x = 0 := by
      rcases not_and_or.mp hI with h0 | h1
      · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (lt_of_not_ge h0 : x < 0)] with t ht
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
        simp [d,h.deriv_eq]
      · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge h1 : 1 < x)] with t ht
          exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
        simp [d,h.deriv_eq]
    simpa only [hz,norm_zero] using (le_max_right M 0)

variable {X : Type*} [MetricSpace X]

/-- Actual scalar radial multiplier: transition from zero at clearance
Rδ to one at clearance (R+1)δ. The cone-free multiplier is identically 1. -/
def q32RadialCutoff (sing : Finset X) (R δ : ℝ) (x : X) : ℝ :=
  if sing.Nonempty then Real.smoothTransition (Metric.infDist x (↑sing : Set X) / δ - R) else 1

theorem q32_radialCutoff_mem (sing : Finset X) (R δ : ℝ) (x : X) :
    q32RadialCutoff sing R δ x ∈ Icc 0 1 := by
  unfold q32RadialCutoff
  split
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem q32_radialCutoff_zero (sing : Finset X) (hS : sing.Nonempty) (R δ : ℝ)
    (hδ : 0 < δ) (x : X) (hx : Metric.infDist x (↑sing : Set X) ≤ R*δ) :
    q32RadialCutoff sing R δ x = 0 := by
  rw [q32RadialCutoff,if_pos hS]
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((div_le_iff₀ hδ).mpr hx)

theorem q32_radialCutoff_one (sing : Finset X) (R δ : ℝ) (hδ : 0 < δ)
    (x : X) (hx : x ∉ q32CoefficientTube sing (R+1) δ) :
    q32RadialCutoff sing R δ x = 1 := by
  unfold q32RadialCutoff
  split
  next hs =>
    rw [q32CoefficientTube,if_pos hs] at hx
    have h := (le_div_iff₀ hδ).mpr (le_of_not_ge hx)
    apply Real.smoothTransition.one_of_one_le
    linarith
  · rfl

theorem q32_radialCutoff_lipschitz (sing : Finset X) :
    ∃ C : ℝ≥0, ∀ R δ : ℝ, 0 < δ →
      LipschitzWith (C * Real.toNNReal δ⁻¹) (q32RadialCutoff sing R δ) := by
  obtain ⟨C,hC⟩ := q32_transition_lipschitz
  refine ⟨C,?_⟩
  intro R δ hδ
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold q32RadialCutoff
  split
  · let r (x : X) := Metric.infDist x (↑sing : Set X)
    have hl := hC.dist_le_mul (r x / δ - R) (r y / δ - R)
    have h1 := (Metric.lipschitz_infDist_pt (↑sing : Set X)).dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h1
    change |r x - r y| ≤ dist x y at h1
    have h2 : dist (r x / δ - R) (r y / δ - R) ≤ δ⁻¹ * dist x y := by
      rw [Real.dist_eq,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hδ,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
    exact hl.trans (by
      simpa only [NNReal.coe_mul,Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le),mul_assoc] using
        mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
  · rw [dist_self]
    positivity

#print axioms q32_transition_lipschitz
#print axioms q32_radialCutoff_lipschitz
end Q32.FlatSurface.FourierParallel
