import Q32CoefficientTubeGeometry
import Q32CoefficientKernelBudget

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32RealMultiplier {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a : Lp ℂ 2 μ) (χ : α → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) : Lp ℂ 2 μ :=
  ((Lp.memLp a).norm.mono' (hχ.aestronglyMeasurable.smul (Lp.memLp a).aestronglyMeasurable)
    (Eventually.of_forall (fun x =>
      (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x))))).toLp
      (fun x => χ x • a x)

theorem q32RealMultiplier_coe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a : Lp ℂ 2 μ) (χ : α → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) :
    (fun x => q32RealMultiplier a χ hχ hχ₁ x) =ᵐ[μ] fun x => χ x • a x := by
  unfold q32RealMultiplier
  exact MemLp.coeFn_toLp _

/-- The exact normalized smoother contracts the L∞ height. -/
theorem q32_positionSmoothing_ae_height (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) (H : ℝ) (ha : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) :
    ∀ᵐ z ∂μ.liouville, ‖positionSmoothing surface μ F δ a z‖ ≤ H := by
  simpa only [positionSmoothing,Real.norm_eq_abs,abs_of_nonneg (planeKernel_nonneg _),
    planeKernel_integral,one_mul] using
    q32_positionKernel_ae_height surface μ F planeKernel planeKernel_integrable
      planeKernel_smooth.continuous.measurable (-δ) a H ha

/-- Multiplying the true smoothing by any [0,1]-valued measurable
cutoff, equal to one off the small tube, does not change its strong L²
limit. No global smoothness assumption enters this step. -/
theorem q32_cutoffSmoothing_tendsto (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (L : ℝ) (S : Q32CoefficientTubeScales surface μ L) (a : PhaseL2 surface μ)
    (H : ℝ) (hH : 0 ≤ H) (ha : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H)
    (χ : ℕ → RegularPhase surface → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hχb : ∀ n z, χ n z ∈ Icc 0 1)
    (hone : ∀ n z, phaseProj surface z ∉ q32CoefficientTube sing L (S.δ n) → χ n z = 1) :
    Tendsto (fun n => q32RealMultiplier (positionSmoothing surface μ F (S.δ n) a) (χ n)
      (hχ n) (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hχb n z).1]; exact (hχb n z).2))
      atTop (𝓝 a) := by
  letI : ProperSpace X := surface.proper
  let w n := positionSmoothing surface μ F (S.δ n) a
  let v n := q32RealMultiplier (w n) (χ n) (hχ n)
    (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hχb n z).1]; exact (hχb n z).2)
  have hc n : ∀ᵐ z ∂μ.liouville, (v n-w n) z = (χ n z - 1) • w n z := by
    filter_upwards [Lp.coeFn_sub (v n) (w n), q32RealMultiplier_coe (w n) (χ n) (hχ n)
      (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hχb n z).1]; exact (hχb n z).2)] with z h1 h2
    change (v n-w n) z = v n z-w n z at h1
    rw [h1,h2,sub_smul,one_smul]
  have hn n : ‖v n-w n‖ ≤ (H*S.δ n)*Real.sqrt S.D := by
    let E := phaseProj surface ⁻¹' q32CoefficientTube sing L (S.δ n)
    have hm : MeasurableSet E := (S.measurable n).preimage
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
    refine q32_annular_L2_norm μ.liouville E hm _ _ _ _ (S.pos n)
      (mul_nonneg hH (S.pos n).le) S.D_nonneg (S.mass n) ?_ ?_
    · filter_upwards [hc n,q32_positionSmoothing_ae_height surface μ F (S.δ n) a H ha] with z h1 h2 hz
      rw [h1,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hχb n z).2),
        mul_div_cancel_right₀ H (S.pos n).ne']
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχb n z).1])).trans h2
    · filter_upwards [hc n] with z h1 hz
      rw [h1,hone n z hz,sub_self,zero_smul]
  have hw : Tendsto w atTop (𝓝 a) :=
    (positionSmoothing_tendsto surface μ F a).comp S.tendsto_zero
  have hbound : Tendsto (fun n => (H*S.δ n)*Real.sqrt S.D) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (S.tendsto_zero.const_mul H).mul_const (Real.sqrt S.D)
  have hv : Tendsto (fun n => ‖v n-w n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ => norm_nonneg _) hn
  have hd : Tendsto (fun n => v n-w n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hv
  simpa only [sub_add_cancel,zero_add] using hd.add hw

#print axioms q32_positionSmoothing_ae_height
#print axioms q32_cutoffSmoothing_tendsto
end Q32.FlatSurface.FourierParallel
