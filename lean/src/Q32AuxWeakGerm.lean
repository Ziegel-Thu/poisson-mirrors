import Q32RadialSmoothingFrontier
import Q32AuxDiskPositionIntegral
import Q32PlaneTestPartition

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)]

theorem q32_auxChartPull_rigid_germ (h : OrientedFlatAtlas (RegularPart X sing))
    (c : AuxFlatChart (RegularPart X sing)) (e : DirectionChart (RegularPart X sing))
    (U : Set Plane) (hU : IsOpen U) (hUs : U ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion) (hA : EqOn (c.val.symm.trans e.val) A.apply U)
    (a : DirectionBundle h → ℂ) (z : Plane) (hz : z ∈ U) (θ : Direction) :
    auxChartPull h a c (z,θ) = chartPull h a e (A.apply z, θ+A.angle) := by
  have hzc : z ∈ c.val.target := (hUs hz).1
  let p := c.val.symm z
  have hpc : p ∈ c.val.source := c.val.map_target hzc
  have hpe : p ∈ e.val.source := (hUs hz).2
  have hmatch : e.val p = A.apply z := hA hz
  have hze : A.apply z ∈ e.val.target := hmatch ▸ e.val.map_source hpe
  have hnormal : auxDiskMotion c e p hpc hpe = A := by
    apply flatLocalMotion_eq_of_local (c.property e) _ _ hU
    · simpa only [p,c.val.right_inv hzc] using hz
    · exact hA
  have hh : e.val.symm (A.apply z) = p := by
    rw [← hmatch,e.val.left_inv hpe]
  rw [auxChartPull,dif_pos hzc,chartPull,dif_pos hze]
  rw [auxDirectionMk_eq_old h c ⟨p,hpc⟩ θ e hpe]
  change a (directionMk h e p hpe (θ + (auxDiskMotion c e p hpc hpe).angle)) =
    a (directionMk h e (e.val.symm (A.apply z)) _ (θ+A.angle))
  rw [hnormal]
  exact congrArg a ((directionMk_eq_iff h e e _ _ _ _ _ _).mpr
    ⟨hh.symm,by simp [flatChartMotion_self,OrientedRigidMotion.one]⟩)

/-- Rigid pullback of the complete first-order test, with the phase angle
rotated by the actual motion. It works for either horizontal axis ξ. -/
theorem q32_axis_test_derivative_rigid (A : OrientedRigidMotion)
    (φ : Plane → ℝ) (hφ : Differentiable ℝ φ) (z : Plane) (θ : Direction)
    (ξ : Plane) :
    fderiv ℝ (φ ∘ A.symm.apply) (A.apply z) (directionVector (θ+A.angle)*ξ) =
      fderiv ℝ φ z (directionVector θ*ξ) := by
  let f := φ ∘ A.symm.apply
  let L : Plane →L[ℝ] Plane := ContinuousLinearMap.mul ℝ ℂ (A.rotation : ℂ)
  have hA : HasFDerivAt A.apply L z := by
    change HasFDerivAt (fun y => L y + A.translation) L z
    exact L.hasFDerivAt.add_const _
  have hS : Differentiable ℝ A.symm.apply := (orientedRigid_contDiff A.symm).differentiable (by simp)
  have hf : Differentiable ℝ f := hφ.comp hS
  have he : (f ∘ A.apply) = φ := by
    funext y
    simp [f,Function.comp_def,OrientedRigidMotion.symm_apply_apply]
  have hh := (hf (A.apply z)).hasFDerivAt.comp z hA
  rw [he] at hh
  have hder := congrArg (fun L : Plane →L[ℝ] ℝ => L (directionVector θ*ξ)) hh.fderiv
  change fderiv ℝ φ z (directionVector θ*ξ) =
    fderiv ℝ f (A.apply z) ((A.rotation : ℂ)*(directionVector θ*ξ)) at hder
  rw [hder]
  congr 1
  simp only [directionVector,Real.Angle.toCircle_add,Circle.coe_mul,OrientedRigidMotion.rotation]
  ring

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

def HasAuxAxis (surface : EuclideanConeSurface X sing)
    (u b : RegularPhase surface → ℂ) (ξ : Plane) (c : AuxFlatChart (RegularPart X sing)) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ c.val.target →
    ∀ ψ : Direction → ℂ, Continuous ψ →
      (∫ z : Plane × Direction, (fderiv ℝ φ z.1 (directionVector z.2*ξ)) •
        (ψ z.2 * auxChartPull surface.regularFlat u c z)
        ∂(((volume : Measure Plane).restrict c.val.target).prod angleHaar)) =
      -(∫ z : Plane × Direction, φ z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z)
        ∂(((volume : Measure Plane).restrict c.val.target).prod angleHaar))

def q32AuxAxisTest (h : OrientedFlatAtlas (RegularPart X sing))
    (u b : DirectionBundle h → ℂ) (ξ : Plane) (c : AuxFlatChart (RegularPart X sing))
    (φ : Plane → ℝ) (ψ : Direction → ℂ) : Prop :=
    (∫ z : Plane × Direction, (fderiv ℝ φ z.1 (directionVector z.2*ξ)) •
      (ψ z.2 * auxChartPull h u c z)
      ∂(((volume : Measure Plane).restrict c.val.target).prod angleHaar)) =
    -(∫ z : Plane × Direction, φ z.1 • (ψ z.2 * auxChartPull h b c z)
      ∂(((volume : Measure Plane).restrict c.val.target).prod angleHaar))

def q32AtlasAxisTest (h : OrientedFlatAtlas (RegularPart X sing))
    (u b : DirectionBundle h → ℂ) (ξ : Plane) (e : DirectionChart (RegularPart X sing))
    (φ : Plane → ℝ) (ψ : Direction → ℂ) : Prop :=
    (∫ z : Plane × Direction, (fderiv ℝ φ z.1 (directionVector z.2*ξ)) •
      (ψ z.2 * chartPull h u e z)
      ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar)) =
    -(∫ z : Plane × Direction, φ z.1 • (ψ z.2 * chartPull h b e z)
      ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar))

/-- Transfer a single weak test supported in a rigid chart overlap.
The equivalence goes in both directions and preserves the actual fields. -/
theorem q32_auxAxis_germ_test_iff
    (surface : EuclideanConeSurface X sing) (u b : RegularPhase surface → ℂ)
    (ξ : Plane) (c : AuxFlatChart (RegularPart X sing)) (e : DirectionChart (RegularPart X sing))
    (U : Set Plane) (hU : IsOpen U) (hUs : U ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion) (hA : EqOn (c.val.symm.trans e.val) A.apply U)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφU : tsupport φ ⊆ U) (ψ : Direction → ℂ) :
    q32AuxAxisTest surface.regularFlat u b ξ c φ ψ ↔
      q32AtlasAxisTest surface.regularFlat u b ξ e (φ ∘ A.symm.apply) (fun θ => ψ (θ-A.angle)) := by
  let φ' := φ ∘ A.symm.apply
  let ψ' (θ : Direction) := ψ (θ - A.angle)
  have hφ'e : tsupport φ' ⊆ e.val.target := by
    intro z hz
    have h := tsupport_comp_subset_preimage (f := A.symm.apply) φ
      (A.symm.isometry.continuous) hz
    have h' := hφU h
    have hp : c.val.symm (A.symm.apply z) ∈ e.val.source := (hUs h').2
    have hE := hA h'
    change e.val (c.val.symm (A.symm.apply z)) = A.apply (A.symm.apply z) at hE
    rw [A.apply_symm_apply] at hE
    exact hE ▸ e.val.map_source hp
  have hφc' : tsupport φ ⊆ c.val.target := fun z hz => (hUs (hφU hz)).1
  let L (z : Plane × Direction) := (fderiv ℝ φ z.1 (directionVector z.2*ξ)) •
    (ψ z.2 * auxChartPull surface.regularFlat u c z)
  let R (z : Plane × Direction) := φ z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z)
  let L' (z : Plane × Direction) := (fderiv ℝ φ' z.1 (directionVector z.2*ξ)) •
    (ψ' z.2 * chartPull surface.regularFlat u e z)
  let R' (z : Plane × Direction) := φ' z.1 • (ψ' z.2 * chartPull surface.regularFlat b e z)
  let M := (volume : Measure Plane).prod angleHaar
  have hSet (V : Set Plane) :
      ((volume : Measure Plane).restrict V).prod angleHaar = M.restrict (V ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ V
  have hzL : ∀ z ∉ c.val.target ×ˢ (univ : Set Direction), L z = 0 := by
    intro z hz
    have hz' : z.1 ∉ tsupport φ := fun hz' => hz ⟨hφc' hz',mem_univ _⟩
    simp [L,fderiv_of_notMem_tsupport ℝ hz']
  have hzR : ∀ z ∉ c.val.target ×ˢ (univ : Set Direction), R z = 0 := by
    intro z hz
    have hz' : z.1 ∉ tsupport φ := fun hz' => hz ⟨hφc' hz',mem_univ _⟩
    simp [R,image_eq_zero_of_notMem_tsupport hz']
  have hzL' : ∀ z ∉ e.val.target ×ˢ (univ : Set Direction), L' z = 0 := by
    intro z hz
    have hz' : z.1 ∉ tsupport φ' := fun hz' => hz ⟨hφ'e hz',mem_univ _⟩
    simp [L',fderiv_of_notMem_tsupport ℝ hz']
  have hzR' : ∀ z ∉ e.val.target ×ˢ (univ : Set Direction), R' z = 0 := by
    intro z hz
    have hz' : z.1 ∉ tsupport φ' := fun hz' => hz ⟨hφ'e hz',mem_univ _⟩
    simp [R',image_eq_zero_of_notMem_tsupport hz']
  let g (z : Plane × Direction) := (A.apply z.1,z.2+A.angle)
  have hg := auxRigid_product_measurePreserving A
  have hEmb : MeasurableEmbedding g :=
    A.toIsometryEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.prodMap
      (Homeomorph.addRight A.angle).toMeasurableEquiv.measurableEmbedding
  have fL (z : Plane × Direction) : L z = L' (g z) := by
    have hder := q32_axis_test_derivative_rigid A φ (hφ.differentiable (by simp)) z.1 z.2 ξ
    change fderiv ℝ φ' (A.apply z.1) (directionVector (z.2+A.angle)*ξ) = _ at hder
    by_cases hz : z.1 ∈ U
    · simp only [L,L',g,ψ',add_sub_cancel_right,hder,
        q32_auxChartPull_rigid_germ surface.regularFlat c e U hU hUs A hA u z.1 hz z.2]
    · have hz' : z.1 ∉ tsupport φ := fun hh => hz (hφU hh)
      simp only [L,L',g,ψ',add_sub_cancel_right,hder,
        fderiv_of_notMem_tsupport ℝ hz',zero_apply,zero_smul]
  have fR (z : Plane × Direction) : R z = R' (g z) := by
    by_cases hz : z.1 ∈ U
    · simp only [R,R',g,ψ',φ',Function.comp_apply,A.symm_apply_apply,add_sub_cancel_right,
        q32_auxChartPull_rigid_germ surface.regularFlat c e U hU hUs A hA b z.1 hz z.2]
    · have hz' : z.1 ∉ tsupport φ := fun hh => hz (hφU hh)
      simp only [R,R',g,φ',Function.comp_apply,A.symm_apply_apply,
        image_eq_zero_of_notMem_tsupport hz',zero_smul]
  change ((∫ z, L z ∂((volume : Measure Plane).restrict c.val.target).prod angleHaar) =
    -(∫ z, R z ∂((volume : Measure Plane).restrict c.val.target).prod angleHaar)) ↔
    ((∫ z, L' z ∂((volume : Measure Plane).restrict e.val.target).prod angleHaar) =
    -(∫ z, R' z ∂((volume : Measure Plane).restrict e.val.target).prod angleHaar))
  rw [hSet c.val.target,setIntegral_eq_integral_of_forall_compl_eq_zero hzL,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzR,
    hSet e.val.target,setIntegral_eq_integral_of_forall_compl_eq_zero hzL',
    setIntegral_eq_integral_of_forall_compl_eq_zero hzR']
  have hgp : MeasurePreserving g M M := hg
  rw [integral_congr_ae (Eventually.of_forall fL),integral_congr_ae (Eventually.of_forall fR)]
  exact iff_of_eq (congrArg₂ (· = ·) (hgp.integral_comp hEmb L')
    (congrArg Neg.neg (hgp.integral_comp hEmb R')))

/-- Transfer a single weak test supported in a rigid chart overlap. The
test is compared on all of phase-coordinate space after zero extension. -/
theorem q32_auxAxis_test_of_atlas_germ
    (surface : EuclideanConeSurface X sing) (u b : RegularPhase surface → ℂ)
    (ξ : Plane) (c : AuxFlatChart (RegularPart X sing)) (e : DirectionChart (RegularPart X sing))
    (U : Set Plane) (hU : IsOpen U) (hUs : U ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion) (hA : EqOn (c.val.symm.trans e.val) A.apply U)
    (hu : HasLocalAxisOn surface u b ξ univ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    (∫ z : Plane × Direction, (fderiv ℝ φ z.1 (directionVector z.2*ξ)) •
      (ψ z.2 * auxChartPull surface.regularFlat u c z)
      ∂(((volume : Measure Plane).restrict c.val.target).prod angleHaar)) =
    -(∫ z : Plane × Direction, φ z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z)
      ∂(((volume : Measure Plane).restrict c.val.target).prod angleHaar)) := by
  let φ' := φ ∘ A.symm.apply
  let ψ' (θ : Direction) := ψ (θ - A.angle)
  have hψ' : Continuous ψ' := hψ.comp (continuous_id.sub continuous_const)
  have hφ' : ContDiff ℝ ∞ φ' := hφ.comp (orientedRigid_contDiff A.symm)
  have hφ'c : HasCompactSupport φ' := hφc.comp_homeomorph A.symm.toIsometryEquiv.toHomeomorph
  have hφ'e : tsupport φ' ⊆ e.val.target := by
    intro z hz
    have h := tsupport_comp_subset_preimage (f := A.symm.apply) φ
      (A.symm.isometry.continuous) hz
    have h' := hφU h
    have hp : c.val.symm (A.symm.apply z) ∈ e.val.source := (hUs h').2
    have hE := hA h'
    change e.val (c.val.symm (A.symm.apply z)) = A.apply (A.symm.apply z) at hE
    rw [A.apply_symm_apply] at hE
    exact hE ▸ e.val.map_source hp
  exact (q32_auxAxis_germ_test_iff surface u b ξ c e U hU hUs A hA φ hφ hφU ψ).mpr
    (hu e φ' hφ' hφ'c hφ'e (by simp) ψ' hψ')

#print axioms q32_auxAxis_germ_test_iff
#print axioms q32_auxAxis_test_of_atlas_germ
#print axioms q32_auxChartPull_rigid_germ
#print axioms q32_axis_test_derivative_rigid
end Q32.FlatSurface.FourierParallel
