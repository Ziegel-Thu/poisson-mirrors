import Q32AuxAxisTransfer
import Q32AuxDiskDerivative
import Q32AllCentersSmoothing

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff Topology
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

private theorem directionVector_continuous : Continuous directionVector := by
  have he : directionVector = fun θ : Direction =>
      (θ.cos : ℂ) + (θ.sin : ℂ) * Complex.I := by
    funext θ
    exact Real.Angle.coe_toCircle θ
  rw [he]
  exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)

private theorem memLp_smul_bounded
    {A : Type*} [MeasurableSpace A] {ν : Measure A} (f : A → ℂ) (hf : MemLp f 2 ν)
    (w : A → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) :
    MemLp (fun x => w x • f x) 2 ν := by
  refine (hf.norm.const_smul C).mono'
    (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable) (Eventually.of_forall ?_)
  intro x
  rw [norm_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_auxTransport_ae_angle_test
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (a b : PhaseL2 surface μ)
    (e : AuxFlatChart (RegularPart X sing)) (hab : HasAuxAxis surface a b 1 e) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.val.target) :
    ∀ᵐ θ ∂angleHaar,
      (∫ y : Plane, fderiv ℝ φ y (directionVector θ) •
        auxChartPull surface.regularFlat a e (y,θ)) =
      -(∫ y : Plane, φ y • auxChartPull surface.regularFlat b e (y,θ)) := by
  let K := tsupport φ
  let ν := (volume : Measure Plane).restrict K
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  letI : IsFiniteMeasure ν := ⟨by simpa [ν, hK] using hc.measure_lt_top (μ := volume)⟩
  let L (p : Plane × Direction) := fderiv ℝ φ p.1 (directionVector p.2) •
    auxChartPull surface.regularFlat a e p
  let R (p : Plane × Direction) := φ p.1 • auxChartPull surface.regularFlat b e p
  have hleft : ∀ p : Plane × Direction, p.1 ∉ K → L p = 0 := by
    intro p hp
    simp only [L, fderiv_of_notMem_tsupport ℝ hp, zero_apply, zero_smul]
  have hright : ∀ p : Plane × Direction, p.1 ∉ K → R p = 0 := by
    intro p hp
    simp only [R, image_eq_zero_of_notMem_tsupport hp, zero_smul]
  let νe := (volume : Measure Plane).restrict e.val.target
  have hν : ν.prod angleHaar ≤ νe.prod angleHaar :=
    Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl
  have hA := (auxChartPull_memLp_two surface μ e a).mono_measure hν
  have hB := (auxChartPull_memLp_two surface μ e b).mono_measure hν
  obtain ⟨CL, hCL⟩ := hc.fderiv ℝ |>.exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  obtain ⟨CR, hCR⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hL : MemLp L 2 (ν.prod angleHaar) := by
    refine memLp_smul_bounded _ hA _ ?_ CL (fun p => ?_)
    · exact (((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        (directionVector_continuous.comp continuous_snd)).measurable
    · exact ((fderiv ℝ φ p.1).le_opNorm _).trans (by
        simpa only [norm_directionVector, mul_one] using hCL p.1)
  have hR : MemLp R 2 (ν.prod angleHaar) :=
    memLp_smul_bounded _ hB _ (hφ.continuous.measurable.comp measurable_fst) CR
      (fun p => hCR p.1)
  let Q (p : Plane × Direction) := L p + R p
  have hQ : MemLp Q 2 (ν.prod angleHaar) := hL.add hR
  have hνeq : ν.prod angleHaar = (νe.prod angleHaar).restrict (K ×ˢ univ) := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    congr 1
    change (volume : Measure Plane).restrict K = (volume.restrict e.val.target).restrict K
    rw [Measure.restrict_restrict hK, inter_eq_left.mpr hs]
  have heq (j : ℤ) :
      (∫ p, fourier (-j) p.2 * Q p ∂(ν.prod angleHaar)) =
        ∫ p, fourier (-j) p.2 * Q p ∂(νe.prod angleHaar) := by
    rw [hνeq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hp' : p.1 ∉ K := fun hk => hp ⟨hk, mem_univ _⟩
    simp [Q, hleft p hp', hright p hp']
  have htests (j : ℤ) : (∫ p, fourier (-j) p.2 * Q p ∂(ν.prod angleHaar)) = 0 := by
    have hψ : Continuous (fun θ : Direction => fourier (-j) θ) :=
      (fourier (-j)).continuous
    have htemp := hab φ hφ hc hs (fun θ => fourier (-j) θ) hψ
    rw [heq]
    let W (p : Plane × Direction) := fourier (-j) p.2
    have hW : Measurable W := hψ.measurable.comp measurable_snd
    have hl : Integrable (fun p => W p * L p) (ν.prod angleHaar) := by
      refine (hL.integrable (by norm_num)).mono (hW.aestronglyMeasurable.mul hL.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      simp [W, fourier_apply]
    have hr : Integrable (fun p => W p * R p) (ν.prod angleHaar) := by
      refine (hR.integrable (by norm_num)).mono (hW.aestronglyMeasurable.mul hR.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      simp [W, fourier_apply]
    rw [hνeq] at hl hr
    have hl' : Integrable (fun p => W p * L p) (νe.prod angleHaar) :=
      IntegrableOn.integrable_of_forall_notMem_eq_zero hl (fun p hp => by
        rw [hleft p (fun h => hp ⟨h, mem_univ _⟩), mul_zero])
    have hr' : Integrable (fun p => W p * R p) (νe.prod angleHaar) :=
      IntegrableOn.integrable_of_forall_notMem_eq_zero hr (fun p hp => by
        rw [hright p (fun h => hp ⟨h, mem_univ _⟩), mul_zero])
    change (∫ p, W p * (L p + R p) ∂(νe.prod angleHaar)) = 0
    simp_rw [mul_add]
    rw [integral_add hl' hr']
    have hcomm (k : ℝ) (s t : ℂ) : s * (k • t) = k • (s * t) := by simp only [Complex.real_smul]; ring
    apply add_eq_zero_iff_eq_neg.mpr
    simpa only [Q, W, L, R, hcomm,mul_one] using htemp
  have hzero := angle_fiber_integral_zero_of_product_tests ν Q hQ htests
  have hlint := (hL.integrable (by norm_num)).prod_left_ae
  have hrint := (hR.integrable (by norm_num)).prod_left_ae
  filter_upwards [hzero, hlint, hrint] with θ hz hl hr
  change (∫ y : Plane, L (y,θ) ∂volume) = -(∫ y : Plane, R (y,θ) ∂volume)
  have hL' := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure Plane)) (fun y hy => hleft (y,θ) hy)
  have hR' := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure Plane)) (fun y hy => hright (y,θ) hy)
  rw [← hL', ← hR']
  change (∫ y : Plane, Q (y,θ) ∂ν) = 0 at hz
  rw [show (fun y : Plane => Q (y,θ)) = (fun y => L (y,θ) + R (y,θ)) from rfl,
    integral_add hl hr] at hz
  exact add_eq_zero_iff_eq_neg.mp hz

/-- Safe fixed-center position convolutions commute with the actual weak
transport equation. The a.e. statement is in direction, at fixed center. -/
theorem q32_auxTransport_planar_convolution_commutes_at
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (a b : PhaseL2 surface μ)
    (e : AuxFlatChart (RegularPart X sing)) (hab : HasAuxAxis surface a b 1 e) (δ : ℝ) (hδ : 0 < δ)
    (x : Plane) (hball : Metric.closedBall x δ ⊆ e.val.target) :
    ∀ᵐ θ ∂angleHaar,
      let f := fun y : Plane => auxChartPull surface.regularFlat a e (y,θ)
      let g := fun y : Plane => auxChartPull surface.regularFlat b e (y,θ)
      fderiv ℝ (planeSmooth δ f) x (directionVector θ) = planeSmooth δ g x := by
  let φ (y : Plane) := planeKernelScaled δ (x-y)
  have hφ : ContDiff ℝ ∞ φ := (planeKernelScaled_smooth δ hδ).comp
    (by show ContDiff ℝ ∞ (fun y : Plane => x-y); fun_prop)
  have hc : HasCompactSupport φ :=
    (planeKernelScaled_hasCompactSupport δ hδ).comp_homeomorph (Homeomorph.subLeft x)
  have hs : tsupport φ ⊆ e.val.target := by
    intro y hy
    apply hball
    have hpre : x - y ∈ tsupport (planeKernelScaled δ) :=
      tsupport_comp_subset_preimage (f := fun y : Plane => x-y) _
        (by fun_prop) hy
    have hy' := planeKernelScaled_tsupport δ hδ hpre
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact hy'
  have hD (y v : Plane) : fderiv ℝ φ y v = -planeKernelDerivScaled δ v (x-y) := by
    have hk := ((planeKernelScaled_smooth δ hδ).differentiable (by simp) (x-y)).hasFDerivAt
    have hi : HasFDerivAt (fun w : Plane => x-w) (-(ContinuousLinearMap.id ℝ Plane)) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have h := hk.comp y hi
    simpa only [φ, planeKernelDerivScaled, Function.comp_def, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg] using
        congrArg (fun L : Plane →L[ℝ] ℝ => L v) h.fderiv
  filter_upwards [q32_auxTransport_ae_angle_test surface μ a b e hab φ hφ hc hs,
    position_auxChart_fiber_memLp surface μ e a] with θ ht hf
  let f := fun y : Plane => auxChartPull surface.regularFlat a e (y,θ)
  let g := fun y : Plane => auxChartPull surface.regularFlat b e (y,θ)
  let v := directionVector θ
  change fderiv ℝ (planeSmooth δ f) x v = planeSmooth δ g x
  rw [← planeSmoothDeriv_eq_fderiv δ hδ v f hf]
  change (∫ y : Plane, fderiv ℝ φ y v • f y) = -(∫ y : Plane, φ y • g y) at ht
  simp_rw [hD, neg_smul, integral_neg] at ht
  have hh := neg_inj.mp ht
  unfold planeSmoothDeriv planeSmooth
  rw [← integral_sub_left_eq_self (fun y : Plane => planeKernelDerivScaled δ v y • f (x-y)) volume x,
    ← integral_sub_left_eq_self (fun y : Plane => planeKernelScaled δ y • g (x-y)) volume x]
  simpa only [φ, sub_sub_cancel] using hh

theorem q32_aux_all_safe_centers_smoothing (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a b : PhaseL2 surface μ)
    (e : AuxFlatChart (RegularPart X sing)) (hab : HasAuxAxis surface a b 1 e)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ θ ∂angleHaar,
      let f := fun x : Plane => auxChartPull surface.regularFlat a e (x,θ)
      let g := fun x : Plane => auxChartPull surface.regularFlat b e (x,θ)
      MemLp f 2 volume ∧ MemLp g 2 volume ∧
      ∀ x : Plane, Metric.closedBall x δ ⊆ e.val.target →
        (fderiv ℝ (planeSmooth δ f) x) (directionVector θ) = planeSmooth δ g x := by
  let S := {x : Plane | Metric.closedBall x δ ⊆ e.val.target}
  obtain ⟨D,hD,hdense⟩ := exists_countable_dense S
  letI : Countable D := hD.to_subtype
  have h := ae_all_iff.mpr (fun z : D =>
    q32_auxTransport_planar_convolution_commutes_at surface μ a b e hab δ hδ z.val.val z.val.property)
  filter_upwards [h,position_auxChart_fiber_memLp surface μ e a,
    position_auxChart_fiber_memLp surface μ e b] with θ hθ ha hb
  refine ⟨ha,hb,?_⟩
  let f := fun x : Plane => auxChartPull surface.regularFlat a e (x,θ)
  let g := fun x : Plane => auxChartPull surface.regularFlat b e (x,θ)
  have hF : Continuous (fun x : S => fderiv ℝ (planeSmooth δ f) x.val (directionVector θ)) :=
    (((contDiff_planeSmooth δ hδ f ha).continuous_fderiv (by simp)).clm_apply
      continuous_const).comp continuous_subtype_val
  have hG : Continuous (fun x : S => planeSmooth δ g x.val) :=
    (contDiff_planeSmooth δ hδ g hb).continuous.comp continuous_subtype_val
  have he := Continuous.ext_on hdense hF hG (fun x hx => hθ ⟨x,hx⟩)
  exact fun x hx => congrFun he ⟨x,hx⟩

theorem q32_auxChartPull_ae_congr (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : AuxFlatChart (RegularPart X sing))
    {a b : RegularPhase surface → ℂ} (h : a =ᵐ[μ.liouville] b) :
    auxChartPull surface.regularFlat a e =ᵐ[
      ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      auxChartPull surface.regularFlat b e := by
  letI : ProperSpace X := surface.proper
  let D := phaseAuxDom surface.regularFlat e
  have hD : MeasurableSet D :=
    (e.val.open_source.preimage (directionProj_continuous surface.regularFlat)).measurableSet
  have hA := ae_restrict_of_ae (s := D) h
  rw [← map_comap_subtype_coe hD] at hA
  have hsub := ((MeasurableEmbedding.subtype_coe hD).ae_map_iff.mp hA)
  rw [← (auxPhaseCoord_measurePreserving surface.regularFlat μ e).map_eq]
  apply (auxPhaseCoord_measurableEmbedding surface.regularFlat e).ae_map_iff.mpr
  filter_upwards [hsub] with q hq
  rw [auxChartPull_auxPhaseCoord,auxChartPull_auxPhaseCoord]
  exact hq

/-- Raw local invariance suffices for all safe centers of an auxiliary
chart. The AE set of angles works at every center simultaneously. -/
theorem q32_aux_invariant_all_safe_centers_zero (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a : PhaseL2 surface μ)
    (ha : HasLocalTransport surface a 0) (e : AuxFlatChart (RegularPart X sing))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ θ ∂angleHaar,
      let f := fun x : Plane => auxChartPull surface.regularFlat a e (x,θ)
      MemLp f 2 volume ∧
      ∀ x : Plane, Metric.closedBall x δ ⊆ e.val.target →
        fderiv ℝ (planeSmooth δ f) x (directionVector θ) = 0 := by
  let b : PhaseL2 surface μ := 0
  have hb : (fun z => b z) =ᵐ[μ.liouville] (0 : RegularPhase surface → ℂ) := Lp.coeFn_zero ℂ 2 μ.liouville
  have hb' : HasLocalTransport surface a b :=
    q32_localTransport_ae_congr surface μ EventuallyEq.rfl hb.symm ha
  have hab := q32_auxAxis_of_atlas surface μ a b 1 ((q32_localAxisOn_univ_X surface a b).mpr hb') e
  have hP := q32_auxChartPull_ae_congr surface μ e hb
  have hθ : ∀ᵐ θ ∂angleHaar,
      ∀ᵐ x ∂(volume : Measure Plane).restrict e.val.target,
        auxChartPull surface.regularFlat b e (x,θ) =
        auxChartPull surface.regularFlat (0 : RegularPhase surface → ℂ) e (x,θ) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hP)
  filter_upwards [q32_aux_all_safe_centers_smoothing surface μ a b e hab δ hδ,hθ] with θ h hzero
  refine ⟨h.1,?_⟩
  intro x hx
  rw [h.2.2 x hx]
  have hz : ∀ᵐ y ∂(volume : Measure Plane), auxChartPull surface.regularFlat b e (y,θ) = 0 := by
    have h1 := (ae_restrict_iff' e.val.open_target.measurableSet).mp hzero
    filter_upwards [h1] with y hy
    by_cases hyt : y ∈ e.val.target
    · simpa [auxChartPull,hyt] using hy hyt
    · simp [auxChartPull,hyt]
  unfold planeSmooth
  apply integral_eq_zero_of_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant
    (volume : Measure Plane) x).ae hz] with y hy
  rw [hy,smul_zero]
  rfl

#print axioms q32_aux_invariant_all_safe_centers_zero
#print axioms q32_auxTransport_planar_convolution_commutes_at
#print axioms q32_aux_all_safe_centers_smoothing
end Q32.FlatSurface.FourierParallel
