import Q32WeakPureModes
import FourierParallelRecurrenceTests

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

local instance : CompactSpace Direction := by
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

private theorem pure_mode_transport_test (V : Set Plane) (j : ℤ) (a gx gy : Plane → ℂ)
    (hx : HasWeakDerivOn V 1 a gx) (hy : HasWeakDerivOn V Complex.I a gy)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    let ν := ((volume : Measure Plane).restrict V).prod angleHaar
    (∫ w : Plane × Direction, ((fderiv ℝ φ w.1) (directionVector w.2)) •
        (ψ w.2 * (fourier j w.2 * a w.1)) ∂ν) =
      -(∫ w : Plane × Direction, φ w.1 • (ψ w.2 *
        (fourier (j+1) w.2 * ((gx w.1 - Complex.I * gy w.1) / 2) +
         fourier (j-1) w.2 * ((gx w.1 + Complex.I * gy w.1) / 2))) ∂ν) := by
  dsimp only
  let ν := (volume : Measure Plane).restrict V
  let A (θ : Direction) := ψ θ * fourier j θ * (θ.cos : ℂ)
  let B (θ : Direction) := ψ θ * fourier j θ * (θ.sin : ℂ)
  have iA : Integrable A angleHaar :=
    ((hψ.mul (fourier j).continuous).mul (Complex.continuous_ofReal.comp Real.Angle.continuous_cos)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have iB : Integrable B angleHaar :=
    ((hψ.mul (fourier j).continuous).mul (Complex.continuous_ofReal.comp Real.Angle.continuous_sin)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let ax (z : Plane) := ((fderiv ℝ φ z) 1) • a z
  let ay (z : Plane) := ((fderiv ℝ φ z) Complex.I) • a z
  let bx (z : Plane) := φ z • gx z
  let by' (z : Plane) := φ z • gy z
  have iax : Integrable ax ν := Recurrence.integrable_interior_test_deriv_smul V a hx.1 1 φ hφ hc hs
  have iay : Integrable ay ν := Recurrence.integrable_interior_test_deriv_smul V a hy.1 Complex.I φ hφ hc hs
  have ibx : Integrable bx ν := Recurrence.integrable_interior_test_smul V gx hx.2.1 φ hφ.continuous hc hs
  have iby : Integrable by' ν := Recurrence.integrable_interior_test_smul V gy hy.2.1 φ hφ.continuous hc hs
  have left_eq (w : Plane × Direction) :
      ((fderiv ℝ φ w.1) (directionVector w.2)) • (ψ w.2 * (fourier j w.2 * a w.1)) =
        ax w.1 * A w.2 + ay w.1 * B w.2 := by
    have hd : directionVector w.2 = w.2.cos • (1 : ℂ) + w.2.sin • Complex.I := by
      simp [directionVector, Real.Angle.coe_toCircle, Complex.real_smul]
    rw [hd,map_add,map_smul,map_smul]
    simp only [ax,ay,A,B, Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have right_eq (w : Plane × Direction) : φ w.1 • (ψ w.2 *
        (fourier (j+1) w.2 * ((gx w.1 - Complex.I * gy w.1) / 2) +
         fourier (j-1) w.2 * ((gx w.1 + Complex.I * gy w.1) / 2))) =
        bx w.1 * A w.2 + by' w.1 * B w.2 := by
    rw [fourier_add, show j - 1 = j + (-1) by omega, fourier_add, Recurrence.fourier_one_cos_sin,
      Recurrence.fourier_neg_one_cos_sin]
    simp only [A,B,bx,by',Complex.real_smul]
    ring_nf
    simp [Complex.I_sq]
  simp_rw [left_eq, right_eq]
  rw [integral_add (iax.mul_prod iA) (iay.mul_prod iB),
      integral_add (ibx.mul_prod iA) (iby.mul_prod iB)]
  simp_rw [integral_prod_mul]
  rw [show (∫ z, ax z ∂ν) = -(∫ z, bx z ∂ν) from hx.2.2 φ hφ hc hs,
    show (∫ z, ay z ∂ν) = -(∫ z, by' z ∂ν) from hy.2.2 φ hφ hc hs]
  ring

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_chartPull_ae_congr (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    {f g : RegularPhase surface → ℂ} (h : f =ᵐ[μ.liouville] g) :
    chartPull surface.regularFlat f e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      chartPull surface.regularFlat g e := by
  letI : ProperSpace X := surface.proper
  have hloc := ae_restrict_of_ae (s := {q | directionProj surface.regularFlat q ∈ e.val.source}) h
  rw [μ.liouville_chart e] at hloc
  have hsrc := (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mp hloc
  rw [← (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq]
  apply (parallelChartProductMap_measurableEmbedding e).ae_map_iff.mpr
  filter_upwards [hsrc] with w hw
  rw [chartPull_parallelChartProductMap,chartPull_parallelChartProductMap]
  exact hw

theorem q32_angularProjection_chart_actual (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (j : ℤ) (f : RegularPhase surface → ℂ) (hf : MemLp f 2 μ.liouville) :
    chartPull surface.regularFlat (angularProjection surface μ j (hf.toLp f)) e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => fourier j w.2 * chartCoeff surface.regularFlat f e j w.1 := by
  letI : ProperSpace X := surface.proper
  let ν := (volume : Measure Plane).restrict e.val.target
  have ha := q32_chartPull_ae_congr surface μ e hf.coeFn_toLp
  have hfc : chartCoeff surface.regularFlat (hf.toLp f) e j =ᵐ[ν]
      chartCoeff surface.regularFlat f e j := by
    filter_upwards [Measure.ae_ae_of_ae_prod ha] with x hx
    apply integral_congr_ae
    exact hx.mono (fun y hy => congrArg (fourier (-j) y • ·) hy)
  have he := angularProjection_at_chart_ae surface μ j (hf.toLp f) e
  let a := angularProjection surface μ j (hf.toLp f)
  have hloc := ae_restrict_of_ae (s := {q | directionProj surface.regularFlat q ∈ e.val.source}) he
  rw [μ.liouville_chart e] at hloc
  have hsrc := (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).ae_map_iff.mp hloc
  have hmid : chartPull surface.regularFlat a e =ᵐ[ν.prod angleHaar]
      fun w => fourier j w.2 * chartCoeff surface.regularFlat (hf.toLp f) e j w.1 := by
    rw [show ν.prod angleHaar = _ from
      (parallelChartProductMap_measurePreserving surface.regularFlat μ e).map_eq.symm]
    apply (parallelChartProductMap_measurableEmbedding e).ae_map_iff.mpr
    filter_upwards [hsrc] with w hw
    rw [chartPull_parallelChartProductMap]
    have hwsrc : directionProj surface.regularFlat
        (directionChartMap surface.regularFlat e w) ∈ e.val.source := by
      simpa [directionChartMap] using w.1.property
    simpa [directionChartMap, directionLocalEquiv_mk, parallelChartProductMap,
      parallelChartBaseMap, a] using hw hwsrc
  apply hmid.trans
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hfc] with w hw
  exact congrArg (fourier j w.2 * ·) hw

theorem q32_mode_localTransport_of_weakDerivatives (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Q32ModeLocalLeaf surface μ := by
  intro f hf P B hD j e φ hφ hc hs ψ hψ
  obtain ⟨gx,gy,hx,hy,hP,hB⟩ := hD e j
  let a := angularProjection surface μ j (hf.toLp f)
  let ν := ((volume : Measure Plane).restrict e.val.target).prod angleHaar
  have hU := q32_angularProjection_chart_actual surface μ e j f hf
  have hsum := q32_chartPull_ae_congr surface μ e (Lp.coeFn_add (P j) (B j))
  have hsum' : chartPull surface.regularFlat (P j + B j : PhaseL2 surface μ) e =ᵐ[ν]
      fun w => fourier (j+1) w.2 * ((gx w.1 - Complex.I * gy w.1) / 2) +
        fourier (j-1) w.2 * ((gx w.1 + Complex.I * gy w.1) / 2) := by
    filter_upwards [hsum,hP,hB] with w h₁ h₂ h₃
    rw [h₁]
    by_cases ht : w.1 ∈ e.val.target
    · rw [chartPull,dif_pos ht] at h₂ h₃
      simp only [chartPull, dif_pos ht, Pi.add_apply, h₂,h₃]
    · rw [chartPull,dif_neg ht] at h₂ h₃
      simp only [chartPull, dif_neg ht, ← h₂, ← h₃, add_zero]
  calc
    _ = ∫ w : Plane × Direction, ((fderiv ℝ φ w.1) (directionVector w.2)) •
        (ψ w.2 * (fourier j w.2 * chartCoeff surface.regularFlat f e j w.1)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hU] with w hw
      rw [hw]
    _ = -(∫ w : Plane × Direction, φ w.1 • (ψ w.2 *
        (fourier (j+1) w.2 * ((gx w.1 - Complex.I * gy w.1) / 2) +
         fourier (j-1) w.2 * ((gx w.1 + Complex.I * gy w.1) / 2))) ∂ν) :=
      pure_mode_transport_test _ j _ gx gy hx hy φ hφ hc hs ψ hψ
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hsum'] with w hw
      rw [hw]

#print axioms q32_mode_localTransport_of_weakDerivatives
end Q32.FlatSurface.FourierParallel
