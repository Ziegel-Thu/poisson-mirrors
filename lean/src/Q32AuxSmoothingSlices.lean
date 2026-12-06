import Q32AuxInvariantSmoothing
import Q32AuxSafeBuffer

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_ae_phase_to_auxChart (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (c : AuxFlatChart (RegularPart X sing))
    (Q : RegularPhase surface → Prop) (hQ : ∀ᵐ q ∂μ.liouville, Q q) :
    ∀ᵐ z : Plane × Direction ∂((volume : Measure Plane).restrict c.val.target).prod angleHaar,
      ∀ hz : z.1 ∈ c.val.target,
        Q (auxDirectionMk surface.regularFlat c ⟨c.val.symm z.1,c.val.map_target hz⟩ z.2) := by
  letI : ProperSpace X := surface.proper
  let D := phaseAuxDom surface.regularFlat c
  have hD : MeasurableSet D :=
    (c.val.open_source.preimage (directionProj_continuous surface.regularFlat)).measurableSet
  have hA := ae_restrict_of_ae (s := D) hQ
  rw [← map_comap_subtype_coe hD] at hA
  have hsub := ((MeasurableEmbedding.subtype_coe hD).ae_map_iff.mp hA)
  rw [← (auxPhaseCoord_measurePreserving surface.regularFlat μ c).map_eq]
  apply (auxPhaseCoord_measurableEmbedding surface.regularFlat c).ae_map_iff.mpr
  filter_upwards [hsub] with z hz hZ
  let r := auxDirectionEquiv surface.regularFlat c z
  change Q (auxDirectionMk surface.regularFlat c
    ⟨c.val.symm (c.val r.1.val),c.val.map_target hZ⟩ r.2)
  have he : (⟨c.val.symm (c.val r.1.val),c.val.map_target hZ⟩ : c.val.source) = r.1 :=
    Subtype.ext (c.val.left_inv r.1.property)
  rw [he]
  have eq : auxDirectionMk surface.regularFlat c r.1 r.2 = z.val :=
    congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat c).symm_apply_apply z)
  rwa [eq]

/-- Two buffers centered at the same point provide a nonempty open
neighborhood on which both δ-convolution operations can be read in
one and the same auxiliary chart. -/
def q32AuxInnerPatch (c : AuxFlatChart (RegularPart X sing))
    (p : RegularPart X sing) (δ : ℝ) : Set Plane :=
  (c.val.target ∩ c.val.symm ⁻¹' Metric.ball p δ) ∩ Metric.ball (c.val p) δ

theorem q32_auxInnerPatch_open (c : AuxFlatChart (RegularPart X sing))
    (p : RegularPart X sing) (δ : ℝ) : IsOpen (q32AuxInnerPatch c p δ) :=
  (c.val.isOpen_inter_preimage_symm Metric.isOpen_ball).inter Metric.isOpen_ball

/-- The Hilbert-space smoother and its signed transverse derivative
are the corresponding planar slice functions on the buffered patch. -/
theorem q32_aux_smoothed_pair_slice (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (c : AuxFlatChart (RegularPart X sing)) (p : RegularPart X sing) (δ : ℝ) (hδ : 0 < δ)
    (hsource : Metric.ball p (4*δ) ⊆ c.val.source)
    (htarget : Metric.ball (c.val p) (4*δ) ⊆ c.val.target)
    (a : PhaseL2 surface μ) (ha : HasLocalTransport surface a 0) :
    ∀ᵐ θ ∂angleHaar,
      let f := fun x : Plane => auxChartPull surface.regularFlat a c (x,θ)
      let W := q32AuxInnerPatch c p δ
      ContDiff ℝ ∞ (planeSmooth δ f) ∧
      (∀ x ∈ W, fderiv ℝ (planeSmooth δ f) x (directionVector θ) = 0) ∧
      (∀ᵐ x ∂(volume : Measure Plane).restrict W,
        auxChartPull surface.regularFlat (positionSmoothing surface μ F δ a) c (x,θ) =
          planeSmooth δ f x ∧
        auxChartPull surface.regularFlat (q32TransverseSmooth surface μ F δ a) c (x,θ) =
          fderiv ℝ (planeSmooth δ f) x (directionVector θ*Complex.I)) := by
  let W := q32AuxInnerPatch c p δ
  have hW := q32_auxInnerPatch_open c p δ
  have hWt : W ⊆ c.val.target := fun _ h => h.1.1
  have hbuf (z : Plane) (hz : z ∈ W) (y : RegularPart X sing)
      (hy : dist y.val (c.val.symm z).val < 2*δ) : y ∈ c.val.source := by
    apply hsource
    rw [Metric.mem_ball]
    have hh := Metric.mem_ball.mp hz.1.2
    change dist (c.val.symm z).val p.val < δ at hh
    change dist y.val p.val < 4*δ
    linarith [dist_triangle y.val (c.val.symm z).val p.val]
  have hball (z : Plane) (hz : z ∈ W) :
      Metric.closedBall z δ ⊆ c.val.target := by
    intro y hy
    apply htarget
    have h1 := Metric.mem_closedBall.mp hy
    have h2 := Metric.mem_ball.mp hz.2
    rw [Metric.mem_ball]
    linarith [dist_triangle y z (c.val p)]
  let S := positionSmoothing surface μ F δ a
  let T := q32TransverseSmooth surface μ F δ a
  have h2δ : δ < 2*δ := by linarith
  have hP := positionSmoothing_eq_aux_planar_convolution surface μ F c δ (2*δ) hδ h2δ a
  have hQ := positionDerivativeKernel_eq_auxChart_fderiv_ae surface μ F c δ (2*δ) hδ h2δ Complex.I a
  have hTr := Lp.coeFn_smul δ⁻¹
    (positionKernelAverage surface μ F (positionDerivativeWeight Complex.I) (-δ) a)
  let ν := (volume : Measure Plane).restrict W
  have hm : ν.prod angleHaar ≤ ((volume : Measure Plane).restrict c.val.target).prod angleHaar :=
    Measure.prod_mono (Measure.restrict_mono hWt le_rfl) le_rfl
  have hpair : ∀ᵐ z : Plane × Direction ∂ν.prod angleHaar,
      let f := fun x : Plane => auxChartPull surface.regularFlat a c (x,z.2)
      auxChartPull surface.regularFlat S c z = planeSmooth δ f z.1 ∧
      auxChartPull surface.regularFlat T c z =
        fderiv ℝ (planeSmooth δ f) z.1 (directionVector z.2*Complex.I) := by
    have hloc := q32_ae_phase_to_auxChart surface μ c _ (hP.and (hQ.and hTr))
    have hmW : ∀ᵐ z : Plane × Direction ∂ν.prod angleHaar, z.1 ∈ W :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae
        (ae_restrict_mem (μ := (volume : Measure Plane)) hW.measurableSet)
    filter_upwards [ae_mono hm hloc,hmW] with z hz hzm
    let hp := c.val.map_target (hWt hzm)
    let q := auxDirectionMk surface.regularFlat c ⟨c.val.symm z.1,hp⟩ z.2
    have hproj : directionProj surface.regularFlat q = c.val.symm z.1 :=
      auxDirectionMk_proj surface.regularFlat c _ _
    have hqc : directionProj surface.regularFlat q ∈ c.val.source := hproj.symm ▸ hp
    have hqball : ∀ y : RegularPart X sing,
        y.val ∈ Metric.ball (phaseProj surface q) (2*δ) → y ∈ c.val.source := by
      intro y hy
      apply hbuf z.1 hzm y
      simpa only [phaseProj,hproj,Metric.mem_ball] using hy
    have hps := (hz (hWt hzm)).1 hqc hqball
    have hqt := (hz (hWt hzm)).2.1 hqc hqball
    have htr := (hz (hWt hzm)).2.2
    have heq : auxDirectionEquiv surface.regularFlat c ⟨q,hqc⟩ =
        (⟨c.val.symm z.1,hp⟩,z.2) :=
      auxDirectionEquiv_mk surface.regularFlat c ⟨c.val.symm z.1,hp⟩ z.2
    dsimp only at hps hqt
    rw [heq] at hps hqt
    simp only [c.val.right_inv (hWt hzm)] at hps hqt
    rw [show auxChartPull surface.regularFlat S c z = S q by simp [auxChartPull,hWt hzm,q],
      show auxChartPull surface.regularFlat T c z = T q by simp [auxChartPull,hWt hzm,q]]
    refine ⟨hps,?_⟩
    change (δ⁻¹ • positionKernelAverage surface μ F (positionDerivativeWeight Complex.I) (-δ) a :
      PhaseL2 surface μ) q = _
    rw [htr,Pi.smul_apply,hqt,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  have hθ := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hpair)
  filter_upwards [hθ,q32_aux_invariant_all_safe_centers_zero surface μ a ha c δ hδ] with θ hh hs
  exact ⟨contDiff_planeSmooth δ hδ _ hs.1,fun z hz => hs.2 z (hball z hz),hh⟩

#print axioms q32_ae_phase_to_auxChart
#print axioms q32_aux_smoothed_pair_slice
end Q32.FlatSurface.FourierParallel
