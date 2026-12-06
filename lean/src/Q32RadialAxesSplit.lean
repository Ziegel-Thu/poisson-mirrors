import Q32FixedScaleAxesFrontier
import Q32PhaseCutoffJet

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32BoundedRealMul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a : Lp ℂ 2 μ) (χ : α → ℝ) (hχ : Measurable χ)
    (A : ℝ) (hχA : ∀ z, ‖χ z‖ ≤ A) : Lp ℂ 2 μ :=
  (((Lp.memLp a).norm.const_smul A).mono'
    (hχ.aestronglyMeasurable.smul (Lp.memLp a).aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      change ‖χ z • a z‖ ≤ A * ‖a z‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχA z) (norm_nonneg (a z)))).toLp
      (fun z => χ z • a z)

theorem q32BoundedRealMul_coe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a : Lp ℂ 2 μ) (χ : α → ℝ) (hχ : Measurable χ)
    (A : ℝ) (hχA : ∀ z, ‖χ z‖ ≤ A) :
    (fun z => q32BoundedRealMul a χ hχ A hχA z) =ᵐ[μ] fun z => χ z • a z := by
  unfold q32BoundedRealMul
  exact MemLp.coeFn_toLp _

/-- Uses the actual analytic radial cutoff, and the intrinsic phase jets
whose coordinate matching was already proved in the Stokes work. -/
structure Q32RadialJetData (surface : EuclideanConeSurface X sing) (R δ C : ℝ) where
  smooth : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val)
  measurable : ∀ ξ : Plane, Measurable (q32_phaseCutoffJet surface.regularFlat
    (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val) smooth ξ)
  bound : ∀ ξ : Plane, ‖ξ‖ ≤ 1 → ∀ q,
    ‖q32_phaseCutoffJet surface.regularFlat
      (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val) smooth ξ q‖ ≤ C/δ

omit [MeasurableSpace X] [BorelSpace X] in
def Q32RadialJetGeometryLeaf (surface : EuclideanConeSurface X sing) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → δ < ε →
      (∀ p : {x : X // x ∈ sing}, (R+1)*δ < (surface.cone p).radius) →
      Nonempty (Q32RadialJetData surface R δ C)

def q32RadialJetSmoothField (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (R δ C : ℝ) (J : Q32RadialJetData surface R δ C)
    (a : PhaseL2 surface μ) (ξ : Plane) (hξ : ‖ξ‖ ≤ 1) : PhaseL2 surface μ :=
  q32BoundedRealMul (positionSmoothing surface μ F δ a)
    (q32_phaseCutoffJet surface.regularFlat
      (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val) J.smooth ξ)
    (J.measurable ξ) (C/δ) (J.bound ξ hξ)

def q32RadialCutTransverseField (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (R δ : ℝ) (a : PhaseL2 surface μ) : PhaseL2 surface μ := by
  letI : ProperSpace X := surface.proper
  exact q32RealMultiplier (q32TransverseSmooth surface μ F δ a)
    (q32RadialCutoff sing R δ ∘ phaseProj surface)
    ((q32_radialCutoff_continuous sing R δ).measurable.comp
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))) (by
      intro z
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (q32_radialCutoff_mem sing R δ _).1]
      exact (q32_radialCutoff_mem sing R δ _).2)

/-- Only the analytic weak product identities remain here. Normalization
and annular estimates are done independently. -/
def Q32RadialWeakProductLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) (K : Set X) : Prop :=
  ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → δ < ε → ∀ C : ℝ, ∀ J : Q32RadialJetData surface R δ C,
      ∀ a : PhaseL2 surface μ,
        (∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) →
        HasLocalTransport surface a 0 →
        HasLocalTransport surface (q32RadialApproximant surface μ F R δ a)
          (q32RadialJetSmoothField surface μ F R δ C J a 1 (by simp)) ∧
        HasLocalTransverseTransport surface (q32RadialApproximant surface μ F R δ a)
          (q32RadialJetSmoothField surface μ F R δ C J a Complex.I (by simp) +
            q32RadialCutTransverseField surface μ F R δ a : PhaseL2 surface μ)

theorem q32_transverseSmooth_ae_height (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (H : ℝ)
    (ha : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H) :
    ∀ᵐ z ∂μ.liouville, ‖q32TransverseSmooth surface μ F δ a z‖ ≤
      ((∫ v : Plane, ‖positionDerivativeWeight Complex.I v‖) * H)/δ := by
  let k := positionDerivativeWeight Complex.I
  have hk : Measurable k := (((ContinuousLinearMap.apply ℝ ℝ) Complex.I).continuous.comp
    (planeKernel_smooth.continuous_fderiv (by simp))).measurable
  filter_upwards [q32_positionKernel_ae_height surface μ F k (positionDerivativeWeight_integrable _) hk (-δ) a H ha,
    Lp.coeFn_smul δ⁻¹ (positionKernelAverage surface μ F k (-δ) a)] with z h1 h2
  change ‖(δ⁻¹ • positionKernelAverage surface μ F k (-δ) a : PhaseL2 surface μ) z‖ ≤ _
  rw [h2,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

private theorem q32_radialJet_zero_off_tube (surface : EuclideanConeSurface X sing)
    (R δ C : ℝ) (hδ : 0 < δ) (J : Q32RadialJetData surface R δ C)
    (ξ : Plane) (q : RegularPhase surface)
    (h : phaseProj surface q ∉ q32CoefficientTube sing (R+1) δ) :
    q32_phaseCutoffJet surface.regularFlat
      (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val) J.smooth ξ q = 0 := by
  induction q using Quotient.inductionOn with
  | _ v =>
    rcases v with ⟨e,x,hx,θ⟩
    let U : Set X := (q32CoefficientTube sing (R+1) δ)ᶜ
    have hU : IsOpen U := by
      unfold U q32CoefficientTube
      split
      · exact (isClosed_le (Metric.lipschitz_infDist_pt _).continuous continuous_const).isOpen_compl
      · simp
    let V := e.val.target ∩ e.val.symm ⁻¹' (Subtype.val ⁻¹' U)
    have hV : IsOpen V := e.val.isOpen_inter_preimage_symm (hU.preimage continuous_subtype_val)
    have hEV : e.val x ∈ V := ⟨e.val.map_source hx,by
      change (e.val.symm (e.val x)).val ∈ U
      rw [e.val.left_inv hx]
      exact h⟩
    have heq : (fun z => q32RadialCutoff sing R δ (e.val.symm z).val) =ᶠ[𝓝 (e.val x)] fun _ => (1:ℝ) := by
      filter_upwards [hV.mem_nhds hEV] with z hz
      exact q32_radialCutoff_one sing R δ hδ _ hz.2
    change fderiv ℝ (fun z => q32RadialCutoff sing R δ (e.val.symm z).val) (e.val x)
      (directionVector θ * ξ) = 0
    rw [heq.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (e.val x)).fderiv,zero_apply]

theorem q32_radialAxes_of_jet_and_product (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (K : Set X) (hG : Q32RadialJetGeometryLeaf surface) (hP : Q32RadialWeakProductLeaf surface μ F K) :
    Q32RadialAxesLeaf surface μ F K := by
  obtain ⟨R,ε,hR,hε,hp⟩ := hP
  obtain ⟨C,η,hC,hη,hg⟩ := hG R hR
  let D := ∫ v : Plane, ‖positionDerivativeWeight Complex.I v‖
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  refine ⟨R,C+D,min ε η,hR,add_nonneg hC hD,lt_min hε hη,?_⟩
  intro δ hδ hδη hc a H hH ha hs ht
  obtain ⟨J⟩ := hg δ hδ (hδη.trans_le (min_le_right _ _)) hc
  obtain ⟨hX,hY⟩ := hp δ hδ (hδη.trans_le (min_le_left _ _)) C J a hs ht
  let Xw := q32RadialJetSmoothField surface μ F R δ C J a 1 (by simp)
  let Y0 := q32RadialJetSmoothField surface μ F R δ C J a Complex.I (by simp)
  let Y1 := q32RadialCutTransverseField surface μ F R δ a
  let Jf (ξ : Plane) := q32_phaseCutoffJet surface.regularFlat
    (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val) J.smooth ξ
  have hXrep := q32BoundedRealMul_coe (positionSmoothing surface μ F δ a)
    (Jf 1) (J.measurable 1) (C/δ) (J.bound 1 (by simp))
  have hYrep := q32BoundedRealMul_coe (positionSmoothing surface μ F δ a)
    (Jf Complex.I) (J.measurable Complex.I) (C/δ) (J.bound Complex.I (by simp))
  have hY1rep : (fun z => Y1 z) =ᵐ[μ.liouville] fun z =>
      q32RadialCutoff sing R δ (phaseProj surface z) • q32TransverseSmooth surface μ F δ a z :=
    q32RealMultiplier_coe _ _ _ _
  have hH0 := q32_positionSmoothing_ae_height surface μ F δ a H ha
  have hH1 := q32_transverseSmooth_ae_height surface μ F δ hδ a H ha
  refine ⟨Xw,Y0+Y1,hX,hY,?_,?_,?_⟩
  · filter_upwards [hXrep,hH0] with z hz hh _
    change Xw z = _ at hz
    rw [hz,norm_smul]
    calc
      _ ≤ (C/δ)*H := mul_le_mul (J.bound 1 (by simp) z) hh (norm_nonneg _) (div_nonneg hC hδ.le)
      _ = C*H/δ := by ring
      _ ≤ ((C+D)*H)/δ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hH) hδ.le
  · filter_upwards [hYrep,hY1rep,hH0,hH1,Lp.coeFn_add Y0 Y1] with z hz hz1 hh hh1 hsum _
    change Y0 z = _ at hz
    rw [hsum,Pi.add_apply,hz,hz1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    have hχ := q32_radialCutoff_mem sing R δ (phaseProj surface z)
    have hχnorm : ‖q32RadialCutoff sing R δ (phaseProj surface z)‖ =
        q32RadialCutoff sing R δ (phaseProj surface z) :=
      Real.norm_of_nonneg hχ.1
    rw [hχnorm]
    have h0 := mul_le_mul (J.bound Complex.I (by simp) z) hh (norm_nonneg _) (div_nonneg hC hδ.le)
    have h1 := (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans hh1
    calc
      _ ≤ (C/δ)*H + (D*H)/δ := add_le_add h0 h1
      _ = _ := by ring
  · filter_upwards [hXrep] with z hz hnot
    change Xw z = _ at hz
    have h0 : Jf 1 z = 0 := q32_radialJet_zero_off_tube surface R δ C hδ J 1 z hnot
    rw [hz,h0,zero_smul]

#print axioms q32_radialAxes_of_jet_and_product
end Q32.FlatSurface.FourierParallel
