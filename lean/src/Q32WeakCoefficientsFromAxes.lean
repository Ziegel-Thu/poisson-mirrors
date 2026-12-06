import Q32TransverseFourierTests

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_chartProjection_coe (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing)) (j : ℤ)
    (a : PhaseL2 surface μ) :
    chartPull surface.regularFlat (angularProjection surface μ j a) e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => fourier j w.2 * chartCoeff surface.regularFlat a e j w.1 := by
  have h := q32_angularProjection_chart_actual surface μ e j a (Lp.memLp a)
  simpa only [Lp.toLp_coeFn] using h

private theorem q32_chart_mode_linear (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing)) (j : ℤ)
    (a b : PhaseL2 surface μ) (c d : ℂ) :
    chartPull surface.regularFlat
        (c • angularProjection surface μ j a + d • angularProjection surface μ j b : PhaseL2 surface μ) e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => fourier j w.2 *
        (c * chartCoeff surface.regularFlat a e j w.1 + d * chartCoeff surface.regularFlat b e j w.1) := by
  let A := angularProjection surface μ j a
  let B := angularProjection surface μ j b
  have hcoe : (↑↑(c • A + d • B : PhaseL2 surface μ) : RegularPhase surface → ℂ) =ᵐ[μ.liouville]
      fun q => c * A q + d * B q := by
    filter_upwards [Lp.coeFn_add (c • A) (d • B),Lp.coeFn_smul c A,Lp.coeFn_smul d B]
      with q h hA hB
    simp only [h,Pi.add_apply,hA,hB,Pi.smul_apply,smul_eq_mul]
  have h := q32_chartPull_ae_congr surface μ e hcoe
  have ht : ∀ᵐ w : Plane × Direction ∂((volume : Measure Plane).restrict e.val.target).prod angleHaar,
      w.1 ∈ e.val.target := Measure.quasiMeasurePreserving_fst.tendsto_ae
        (ae_restrict_mem e.val.open_target.measurableSet)
  filter_upwards [h,q32_chartProjection_coe surface μ e j a,q32_chartProjection_coe surface μ e j b,ht]
    with w hw ha hb ht
  rw [hw]
  rw [chartPull,dif_pos ht] at ha hb
  rw [chartPull,dif_pos ht,ha,hb]
  ring

private theorem q32_memLp_locallyIntegrableOn (V : Set Plane) (hV : IsOpen V)
    (f : Plane → ℂ) (hf : MemLp f 2 ((volume : Measure Plane).restrict V)) :
    LocallyIntegrableOn f V volume := by
  apply (locallyIntegrableOn_iff hV.isLocallyClosed).mpr
  intro K hK hc
  letI : IsFiniteMeasure ((volume : Measure Plane).restrict K) := ⟨by simp [hc.measure_lt_top]⟩
  exact (hf.mono_measure (Measure.restrict_mono hK le_rfl)).integrable (by norm_num)

theorem q32_weakCoefficients_of_two_axes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (w Xh Yh : PhaseL2 surface μ)
    (hX : HasLocalTransport surface w Xh) (hY : HasLocalTransverseTransport surface w Yh) :
    HasFourierWeakDerivatives surface μ w
      (q32ProjectedPlus surface μ Xh Yh) (q32ProjectedMinus surface μ Xh Yh) := by
  intro e j
  let U := e.val.target
  let ν := (volume : Measure Plane).restrict U
  let a := chartCoeff surface.regularFlat w e j
  let xp := chartCoeff surface.regularFlat Xh e (j+1)
  let yp := chartCoeff surface.regularFlat Yh e (j+1)
  let xb := chartCoeff surface.regularFlat Xh e (j-1)
  let yb := chartCoeff surface.regularFlat Yh e (j-1)
  let p := fun z => (xp z - Complex.I*yp z)/2
  let b := fun z => (xb z + Complex.I*yb z)/2
  let dx := fun z => p z+b z
  let dy := fun z => Complex.I*(p z-b z)
  have hm (f : PhaseL2 surface μ) (k : ℤ) : MemLp (chartCoeff surface.regularFlat f e k) 2 ν :=
    chartCoeff_memLp_two surface μ _ (Lp.memLp f) e k
  have hp : MemLp p 2 ν := by
    simpa only [p,xp,yp,div_eq_mul_inv,Pi.sub_apply] using
      (((hm Xh (j+1)).sub ((hm Yh (j+1)).const_mul Complex.I)).mul_const ((2:ℂ)⁻¹))
  have hb : MemLp b 2 ν := by
    simpa only [b,xb,yb,div_eq_mul_inv,Pi.add_apply] using
      (((hm Xh (j-1)).add ((hm Yh (j-1)).const_mul Complex.I)).mul_const ((2:ℂ)⁻¹))
  have hli (f : Plane → ℂ) (hf : MemLp f 2 ν) := q32_memLp_locallyIntegrableOn U e.val.open_target f hf
  have ha := hli a (hm w j)
  have hdx := hli dx (hp.add hb)
  have hdy := hli dy ((hp.sub hb).const_mul Complex.I)
  have hP : chartPull surface.regularFlat (q32ProjectedPlus surface μ Xh Yh j) e =ᵐ[ν.prod angleHaar]
      (fun w => fourier (j+1) w.2 * p w.1) := by
    unfold q32ProjectedPlus
    rw [smul_sub,sub_eq_add_neg,smul_smul,← neg_smul]
    exact (q32_chart_mode_linear surface μ e (j+1) Xh Yh ((2:ℂ)⁻¹) (-((2:ℂ)⁻¹ * Complex.I))).mono
      (fun z hz => hz.trans (by dsimp [p,xp,yp]; ring))
  have hB : chartPull surface.regularFlat (q32ProjectedMinus surface μ Xh Yh j) e =ᵐ[ν.prod angleHaar]
      (fun w => fourier (j-1) w.2 * b w.1) := by
    unfold q32ProjectedMinus
    rw [smul_add,smul_smul]
    exact (q32_chart_mode_linear surface μ e (j-1) Xh Yh ((2:ℂ)⁻¹) ((2:ℂ)⁻¹ * Complex.I)).mono
      (fun z hz => hz.trans (by dsimp [b,xb,yb]; ring))
  have ht (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
      (∫ z, (fderiv ℝ φ z) 1 • a z ∂ν) = -(∫ z, φ z • dx z ∂ν) ∧
      (∫ z, (fderiv ℝ φ z) Complex.I • a z ∂ν) = -(∫ z, φ z • dy z ∂ν) := by
    have hi (f : Plane → ℂ) (hf : MemLp f 2 ν) : Integrable (fun z => φ z • f z) ν :=
      Recurrence.integrable_interior_test_smul U f (hli f hf) φ hφ.continuous hc hs
    obtain ⟨hpt,hbt⟩ := q32_two_axis_fourier_tests surface μ w Xh Yh hX hY e j φ hφ hc hs
    have hpin : (∫ z, φ z • p z ∂ν) =
       ((∫ z, φ z • xp z ∂ν) - Complex.I*(∫ z, φ z • yp z ∂ν))/2 := by
      rw [← Recurrence.integral_wirtinger_minus _ _ _ (hi xp (hm Xh _)) (hi yp (hm Yh _))]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by change (φ z : ℂ) * p z = ((φ z : ℂ) * xp z - Complex.I*((φ z : ℂ) * yp z))/2; dsimp [p]; ring
    have hbin : (∫ z, φ z • b z ∂ν) =
       ((∫ z, φ z • xb z ∂ν) + Complex.I*(∫ z, φ z • yb z ∂ν))/2 := by
      rw [← Recurrence.integral_wirtinger_plus _ _ _ (hi xb (hm Xh _)) (hi yb (hm Yh _))]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by change (φ z : ℂ) * b z = ((φ z : ℂ) * xb z + Complex.I*((φ z : ℂ) * yb z))/2; dsimp [b]; ring
    have hpt' : (∫ z, Recurrence.testPartial φ z * a z ∂ν) = -(∫ z, φ z • p z ∂ν) := by
      rw [hpin,← neg_div]
      exact hpt
    have hbt' : (∫ z, Recurrence.testPartialBar φ z * a z ∂ν) = -(∫ z, φ z • b z ∂ν) := by
      rw [hbin,← neg_div]
      exact hbt
    obtain ⟨ip,ib⟩ := Recurrence.test_partials_memLp U φ hφ hc
    have im (k : Plane → ℂ) (hk : MemLp k 2 ν) : Integrable (fun z => k z * a z) ν :=
      memLp_one_iff_integrable.mp ((hm w j).mul' hk)
    constructor
    · have hleft (z : Plane) : (fderiv ℝ φ z) 1 • a z =
          Recurrence.testPartial φ z * a z + Recurrence.testPartialBar φ z * a z := by
        simp only [Recurrence.testPartial,Recurrence.testPartialBar,Complex.real_smul]; ring
      simp_rw [hleft]
      rw [integral_add (im _ ip) (im _ ib),hpt',hbt']
      simp_rw [dx,smul_add]
      rw [integral_add (hi p hp) (hi b hb)]
      ring
    · have hleft (z : Plane) : (fderiv ℝ φ z) Complex.I • a z =
          Complex.I * (Recurrence.testPartial φ z * a z - Recurrence.testPartialBar φ z * a z) := by
        simp only [Recurrence.testPartial,Recurrence.testPartialBar,Complex.real_smul]
        linear_combination (↑((fderiv ℝ φ z) Complex.I) * a z) * Complex.I_sq
      simp_rw [hleft]
      rw [integral_const_mul,integral_sub (im _ ip) (im _ ib),hpt',hbt']
      have hright (z : Plane) : φ z • dy z = Complex.I * (φ z • p z - φ z • b z) := by
        simp only [dy,Complex.real_smul]; ring
      simp_rw [hright]
      rw [integral_const_mul,integral_sub (hi p hp) (hi b hb)]
      ring
  refine ⟨dx,dy,⟨ha,hdx,fun φ hφ hc hs => (ht φ hφ hc hs).1⟩,
    ⟨ha,hdy,fun φ hφ hc hs => (ht φ hφ hc hs).2⟩,?_,?_⟩
  · filter_upwards [hP] with z hz
    rw [hz]
    congr 1
    dsimp only [dx,dy]
    linear_combination (p z.1-b z.1)/2 * Complex.I_sq
  · filter_upwards [hB] with z hz
    rw [hz]
    congr 1
    dsimp only [dx,dy]
    linear_combination -(p z.1-b z.1)/2 * Complex.I_sq

#print axioms q32_weakCoefficients_of_two_axes
end Q32.FlatSurface.FourierParallel
