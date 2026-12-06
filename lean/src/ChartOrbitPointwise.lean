import FourierParallelChartTestDefs
import ChartOrbitQuotient
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- On the actual good flow, a point in this chart has the plus-sign derivative
in the real flow parameter. No strong-domain result is used here. -/
theorem flowChartTest_pointwise_deriv_zero_in_chart
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (ψ : Direction → ℂ)
    (p : RegularPart X sing) (hp : p ∈ e.val.source) (θ : Direction)
    (hg : directionMk surface.regularFlat e p hp θ ∈ F.good) :
    HasDerivAt
      (fun t : ℝ => flowChartTest surface e φ ψ
        (F.map t (directionMk surface.regularFlat e p hp θ)))
      (flowChartDerivative surface e φ ψ
        (directionMk surface.regularFlat e p hp θ)) 0 := by
  let v : Plane := directionVector θ
  let a : Plane := e.val p
  have hline : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a)
  have hscalar : HasDerivAt (fun t : ℝ => φ (a + t • v))
      (fderiv ℝ φ a v) 0 := by
    have hpφ : HasFDerivAt φ (fderiv ℝ φ a) a :=
      (hφ.differentiable (by simp) a).hasFDerivAt
    exact hpφ.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hmodel := (hscalar.smul_const (ψ θ)).star
  have hder :
      flowChartDerivative surface e φ ψ (directionMk surface.regularFlat e p hp θ)
        = star ((fderiv ℝ φ a v) • ψ θ) := by
    simp [flowChartDerivative, liftChartExpression, hp, a, v]
  rw [hder]
  apply hmodel.congr_of_eventuallyEq
  obtain ⟨ε, hε, hs⟩ := F.local_straight e p hp θ hg
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  obtain ⟨p', hp', horbit, hcoord⟩ := hs t (by
    simpa [Real.dist_eq] using (Metric.mem_ball.mp ht))
  rw [horbit]
  simp [flowChartTest, liftChartExpression, hp', hcoord, a, v]

/-- Base-coordinate short-time continuity follows at each good state, with
no global strong continuity of Koopman pullbacks presumed. -/
theorem good_flow_base_continuousAt_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (q : DirectionBundle surface.regularFlat) (hq : q ∈ F.good) :
    ContinuousAt (fun t : ℝ => directionProj surface.regularFlat (F.map t q)) 0 := by
  let p := directionProj surface.regularFlat q
  let e : DirectionChart (RegularPart X sing) := ⟨chartAt Plane p, chart_mem_atlas Plane p⟩
  have hp : p ∈ e.val.source := mem_chart_source Plane p
  let w := directionLocalEquiv surface.regularFlat e ⟨q, hp⟩
  have hrep : directionMk surface.regularFlat e w.1 w.1.property w.2 = q := by
    exact congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply ⟨q, hp⟩)
  obtain ⟨ε, hε, hs⟩ := F.local_straight e w.1 w.1.property w.2 (hrep.symm ▸ hq)
  have hcont : ContinuousAt
      (fun t : ℝ => e.val.symm (e.val w.1 + t • directionVector w.2)) 0 := by
    have hline : Continuous (fun t : ℝ => e.val w.1 + t • directionVector w.2) :=
      continuous_const.add (continuous_id.smul continuous_const)
    apply ContinuousAt.comp _ hline.continuousAt
    apply e.val.continuousAt_symm
    simpa using (e.val.map_source w.1.property)
  apply hcont.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  obtain ⟨p', hp', horbit, hcoord⟩ := hs t (by
    simpa [Real.dist_eq] using (Metric.mem_ball.mp ht))
  rw [← hrep, horbit, ← hcoord, e.val.left_inv hp', directionProj_mk]

/-- The completed tangent dynamics are not needed to handle the chart boundary:
the compact base carrier stays inside the regular chart. -/
theorem flowChartTest_pointwise_deriv_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ e.val.target) (ψ : Direction → ℂ)
    (q : DirectionBundle surface.regularFlat) (hq : q ∈ F.good) :
    HasDerivAt (fun t : ℝ => flowChartTest surface e φ ψ (F.map t q))
      (flowChartDerivative surface e φ ψ q) 0 := by
  classical
  by_cases hqchart : directionProj surface.regularFlat q ∈ e.val.source
  · let w := directionLocalEquiv surface.regularFlat e ⟨q, hqchart⟩
    have hrep : directionMk surface.regularFlat e w.1 w.1.property w.2 = q := by
      exact congrArg Subtype.val ((directionLocalEquiv surface.regularFlat e).symm_apply_apply
        ⟨q, hqchart⟩)
    have hg : directionMk surface.regularFlat e w.1 w.1.property w.2 ∈ F.good := by
      rwa [hrep]
    simpa only [hrep] using
      flowChartTest_pointwise_deriv_zero_in_chart surface μ F e φ hφ ψ w.1
        w.1.property w.2 hg
  · let K : Set (RegularPart X sing) := e.val.symm '' tsupport φ
    have hK : IsClosed K :=
      (IsCompact.image_of_continuousOn hc (e.val.continuousOn_symm.mono hs)).isClosed
    have hKchart : K ⊆ e.val.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact e.val.map_target (hs hy)
    have hvanish : ∀ z, directionProj surface.regularFlat z ∉ K →
        flowChartTest surface e φ ψ z = 0 := by
      intro z hz
      by_cases hzchart : directionProj surface.regularFlat z ∈ e.val.source
      · let w := directionLocalEquiv surface.regularFlat e ⟨z, hzchart⟩
        have hb : (w.1 : RegularPart X sing) = directionProj surface.regularFlat z :=
          directionLocalEquiv_base surface.regularFlat e ⟨z, hzchart⟩
        have hφ0 : φ (e.val w.1) = 0 := by
          by_contra hn
          apply hz
          exact ⟨e.val w.1, subset_tsupport _ hn, (e.val.left_inv w.1.property).trans hb⟩
        simp only [flowChartTest, liftChartExpression, dif_pos hzchart]
        change star (φ (e.val w.1) • ψ w.2) = 0
        rw [hφ0, zero_smul, star_zero]
      · simp [flowChartTest, liftChartExpression, hzchart]
    have havoid : ∀ᶠ t in 𝓝 (0 : ℝ),
        directionProj surface.regularFlat (F.map t q) ∉ K := by
      have hmem : Kᶜ ∈ 𝓝 (directionProj surface.regularFlat (F.map 0 q)) := by
        apply hK.isOpen_compl.mem_nhds
        simpa [F.zero] using (fun hk => hqchart (hKchart hk) :
          directionProj surface.regularFlat q ∉ K)
      exact (good_flow_base_continuousAt_zero surface μ F q hq).tendsto hmem
    have hd0 : flowChartDerivative surface e φ ψ q = 0 := by
      simp [flowChartDerivative, liftChartExpression, hqchart]
    rw [hd0]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (havoid.mono fun t ht => hvanish _ ht)

/-- Shift the pointwise orbit derivative from zero to an arbitrary time.
The same good set is invariant for every time, not merely separately conull. -/
theorem flowChartTest_pointwise_deriv_at
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ e.val.target) (ψ : Direction → ℂ)
    (q : DirectionBundle surface.regularFlat) (hq : q ∈ F.good) (t : ℝ) :
    HasDerivAt (fun r : ℝ => flowChartTest surface e φ ψ (F.map r q))
      (flowChartDerivative surface e φ ψ (F.map t q)) t := by
  have hzero := flowChartTest_pointwise_deriv_zero surface μ F e φ hφ hc hs ψ
    (F.map t q) ((F.good_invariant t q).mp hq)
  have hshift : HasDerivAt (fun r : ℝ => r - t) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const t)
  have hout := hzero.scomp_of_eq t hshift (by simp)
  simpa [Function.comp_def, ← F.add, sub_add_cancel] using hout

/-- The actual chart test on every good orbit has a uniformly bounded
difference quotient once its explicit chart derivative is bounded. -/
theorem flowChartTest_quotient_norm_le
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ e.val.target) (ψ : Direction → ℂ)
    (M : ℝ) (hM : ∀ q, ‖flowChartDerivative surface e φ ψ q‖ ≤ M)
    (q : DirectionBundle surface.regularFlat) (hq : q ∈ F.good) (t : ℝ) (ht : t ≠ 0) :
    ‖t⁻¹ • (flowChartTest surface e φ ψ (F.map t q) - flowChartTest surface e φ ψ q)‖ ≤ M := by
  have h := orbit_quotient_norm_le
    (fun r => flowChartTest surface e φ ψ (F.map r q))
    (fun r => flowChartDerivative surface e φ ψ (F.map r q)) M
    (flowChartTest_pointwise_deriv_at surface μ F e φ hφ hc hs ψ q hq)
    (fun r => hM (F.map r q)) t ht
  simpa only [F.zero] using h

/-- The actual derivative expression is bounded for each smooth compact chart
test. There is no bound assumed on the geodesic flow itself. -/
theorem flowChartDerivative_exists_norm_bound
    (surface : EuclideanConeSurface X sing)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, ‖flowChartDerivative surface e φ ψ q‖ ≤ M := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hc
    (hφ.continuous_fderiv (by simp)).continuousOn
  letI : CompactSpace Direction := by
    change CompactSpace (AddCircle (2 * Real.pi))
    infer_instance
  obtain ⟨D, hD⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ : IsCompact (Set.univ : Set Direction)) hψ.continuousOn
  have hC' (x : Plane) : ‖fderiv ℝ φ x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact le_max_right _ _
  have hD' (θ : Direction) : ‖ψ θ‖ ≤ max D 0 :=
    (hD θ (mem_univ _)).trans (le_max_left _ _)
  refine ⟨max C 0 * max D 0, mul_nonneg (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro q
  by_cases hq : directionProj surface.regularFlat q ∈ e.val.source
  · let w := directionLocalEquiv surface.regularFlat e ⟨q, hq⟩
    simp only [flowChartDerivative, liftChartExpression, dif_pos hq]
    change ‖star (((fderiv ℝ φ (e.val w.1)) (directionVector w.2)) • ψ w.2)‖ ≤ _
    rw [norm_star, norm_smul]
    exact mul_le_mul
      ((ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hC' (e.val w.1)))
      (hD' w.2) (norm_nonneg _) (le_max_right _ _)
  · simp only [flowChartDerivative, liftChartExpression, dif_neg hq, norm_zero]
    exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

#print axioms flowChartTest_pointwise_deriv_zero_in_chart
#print axioms good_flow_base_continuousAt_zero
#print axioms flowChartTest_pointwise_deriv_zero
#print axioms flowChartTest_pointwise_deriv_at
#print axioms flowChartTest_quotient_norm_le
#print axioms flowChartDerivative_exists_norm_bound

end Q32.FlatSurface.FourierParallel
