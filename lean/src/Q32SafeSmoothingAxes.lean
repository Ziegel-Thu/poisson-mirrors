import Q32SmoothingGermToAtlas

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_atlasAxis_test_off_carrier (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (u b : RegularPhase surface → ℂ) (ξ : Plane) (K : Set X)
    (h : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → u z = 0 ∧ b z = 0)
    (φ : Plane → ℝ) (hφs : tsupport φ ⊆ e.val.symm ⁻¹' (Subtype.val ⁻¹' Kᶜ))
    (ψ : Direction → ℂ) :
    q32AtlasAxisTest surface.regularFlat u b ξ e φ ψ := by
  let ν := ((volume : Measure Plane).restrict e.val.target).prod angleHaar
  have ht : ∀ᵐ z : Plane × Direction ∂ν, z.1 ∈ e.val.target :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem e.val.open_target.measurableSet)
  have hh := q32_ae_phase_to_chart surface μ e _ h
  have hL : (∫ z : Plane × Direction, fderiv ℝ φ z.1 (directionVector z.2*ξ) •
      (ψ z.2 * chartPull surface.regularFlat u e z) ∂ν) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hh,ht] with z hz hzt
    by_cases hc : z.1 ∈ tsupport φ
    · have hq := hz hzt (by simpa only [phaseProj,directionProj_mk] using (show (e.val.symm z.1).val ∉ K from hφs hc))
      simp [chartPull,hzt,hq.1]
    · simp [fderiv_of_notMem_tsupport ℝ hc]
  have hR : (∫ z : Plane × Direction, φ z.1 •
      (ψ z.2 * chartPull surface.regularFlat b e z) ∂ν) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hh,ht] with z hz hzt
    by_cases hc : z.1 ∈ tsupport φ
    · have hq := hz hzt (by simpa only [phaseProj,directionProj_mk] using (show (e.val.symm z.1).val ∉ K from hφs hc))
      simp [chartPull,hzt,hq.2]
    · simp [image_eq_zero_of_notMem_tsupport hc]
  unfold q32AtlasAxisTest
  rw [hL,hR,neg_zero]

private theorem q32_safeSmoothed_one_axis (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (R : ℝ) (K : Set X)
    (a : PhaseL2 surface μ) (ha : HasLocalTransport surface a 0)
    (s : Bool)
    (hBuff : ∀ p : RegularPart X sing, p.val ∈ K → p ∈ q32RadialSafeDomain sing R δ →
      ∃ c : AuxFlatChart (RegularPart X sing),
        Metric.ball p (4*δ) ⊆ c.val.source ∧ Metric.ball (c.val p) (4*δ) ⊆ c.val.target)
    (hK : IsClosed K)
    (hSupport : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K →
      positionSmoothing surface μ F δ a z = 0 ∧ q32TransverseSmooth surface μ F δ a z = 0) :
    HasLocalAxisOn surface (positionSmoothing surface μ F δ a)
      (if s then (q32TransverseSmooth surface μ F δ a : RegularPhase surface → ℂ) else 0)
      (if s then Complex.I else 1) (q32RadialSafeDomain sing R δ) := by
  classical
  let u := positionSmoothing surface μ F δ a
  let Y := q32TransverseSmooth surface μ F δ a
  let b : PhaseL2 surface μ := if s then Y else 0
  let ξ : Plane := if s then Complex.I else 1
  have hb : (fun z => b z) =ᵐ[μ.liouville]
      (if s then (Y : RegularPhase surface → ℂ) else 0) := by
    cases s
    · exact Lp.coeFn_zero ℂ 2 μ.liouville
    · exact EventuallyEq.rfl
  have hB : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → u z = 0 ∧ b z = 0 := by
    filter_upwards [hSupport,hb] with z hz hbz hc
    have hh := hz hc
    refine ⟨hh.1,?_⟩
    rw [hbz]
    cases s <;> simp [Y,hh.2]
  have hAxis : HasLocalAxisOn surface u b ξ (q32RadialSafeDomain sing R δ) := by
    apply q32_axisOn_of_atlas_germs surface μ u b ξ
    intro e x hx hxS
    let p := e.val.symm x
    have hpE : p ∈ e.val.source := e.val.map_target hx
    by_cases hpK : p.val ∈ K
    · obtain ⟨c,hc,ht⟩ := hBuff p hpK hxS
      have hpC := hc (Metric.mem_ball_self (show 0 < 4*δ by positivity))
      obtain ⟨U,hU,hcp,hUce,A,hA⟩ := c.property e (c.val p)
        (flatChartTransition_mem_source c.val e.val p hpC hpE)
      let W := q32AuxInnerPatch c p δ
      let U' := U ∩ W
      have hU' : IsOpen U' := hU.inter (q32_auxInnerPatch_open c p δ)
      have hcpW : c.val p ∈ W := ⟨⟨c.val.map_source hpC,
        by change c.val.symm (c.val p) ∈ Metric.ball p δ; rw [c.val.left_inv hpC]; exact Metric.mem_ball_self hδ⟩,Metric.mem_ball_self hδ⟩
      have hcp' : c.val p ∈ U' := ⟨hcp,hcpW⟩
      have hUs : U' ⊆ (c.val.symm.trans e.val).source := inter_subset_left.trans hUce
      have hA' : EqOn (c.val.symm.trans e.val) A.apply U' := hA.mono inter_subset_left
      let V := A.apply '' U'
      have hV : IsOpen V := A.toIsometryEquiv.toHomeomorph.isOpenMap _ hU'
      have hAx : A.apply (c.val p) = x := by
        rw [← hA hcp]
        change e.val (c.val.symm (c.val p)) = x
        rw [c.val.left_inv hpC]
        exact e.val.right_inv hx
      have hxV : x ∈ V := ⟨c.val p,hcp',hAx⟩
      have hVe : V ⊆ e.val.target := by
        rintro y ⟨z,hz,rfl⟩
        rw [← hA' hz]
        exact e.val.map_source ((hUs hz).2)
      refine ⟨V,hV,hxV,hVe,?_⟩
      apply q32_atlasAxis_test_of_aux_germ surface u b ξ c e U' hU' hUs A hA'
      intro φ hφ hφc hφs ψ hψ
      obtain ⟨hX,hY⟩ := q32_aux_smoothed_weak_axis_tests surface μ F c p δ hδ hc ht a ha
        φ hφ hφc (hφs.trans inter_subset_right) ψ hψ
      cases s
      · have hz := q32_auxChartPull_ae_congr surface μ c (Lp.coeFn_zero ℂ 2 μ.liouville)
        unfold q32AuxAxisTest at hX ⊢
        change (∫ z : Plane × Direction, fderiv ℝ φ z.1 (directionVector z.2*1) •
          (ψ z.2 * auxChartPull surface.regularFlat (positionSmoothing surface μ F δ a) c z)
          ∂((volume : Measure Plane).restrict c.val.target).prod angleHaar) = _
        change _ = -(∫ z : Plane × Direction, φ z.1 •
          (ψ z.2 * auxChartPull surface.regularFlat (0 : PhaseL2 surface μ) c z)
          ∂((volume : Measure Plane).restrict c.val.target).prod angleHaar)
        rw [hX]
        congr 1
        apply integral_congr_ae
        filter_upwards [hz] with z hz'
        rw [hz']
      · exact hY
    · let V := e.val.target ∩ e.val.symm ⁻¹' (Subtype.val ⁻¹' Kᶜ)
      have hV : IsOpen V := e.val.isOpen_inter_preimage_symm (hK.isOpen_compl.preimage continuous_subtype_val)
      refine ⟨V,hV,⟨hx,hpK⟩,inter_subset_left,?_⟩
      intro φ hφ hφc hφs ψ hψ
      exact q32_atlasAxis_test_off_carrier surface μ e u b ξ K hB φ
        (hφs.trans inter_subset_right) ψ
  intro e φ hφ hφc hφs hφD ψ hψ
  have hh := hAxis e φ hφ hφc hφs hφD ψ hψ
  have hr := q32_chartPull_ae_congr surface μ e hb
  rw [hh]
  congr 1
  apply integral_congr_ae
  filter_upwards [hr] with z hz
  rw [hz]

theorem q32_safeSmoothingAxes (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (K : Set X) (hK : IsCompact K) : Q32SafeSmoothingAxesLeaf surface μ F K := by
  letI : ProperSpace X := surface.proper
  let C := Metric.cthickening 1 K
  have hC : IsCompact C := hK.cthickening
  obtain ⟨R,ε,hR,hε,hBuf⟩ := q32_compact_aux_safe_dual_buffer surface C hC
  refine ⟨R,min ε 1,hR,lt_min hε zero_lt_one,?_⟩
  intro δ hδ hδε a ha ht
  have hδ1 : δ ≤ 1 := (hδε.trans_le (min_le_right _ _)).le
  have hB (p : RegularPart X sing) (hp : p.val ∈ C) (hs : p ∈ q32RadialSafeDomain sing R δ) :=
    hBuf p hp δ hδ (hδε.trans_le (min_le_left _ _)) hs
  let k := positionDerivativeWeight Complex.I
  have hk : Measurable k := (((ContinuousLinearMap.apply ℝ ℝ) Complex.I).continuous.comp
    (planeKernel_smooth.continuous_fderiv (by simp))).measurable
  have hUnit : ∀ v, 1 < ‖v‖ → k v = 0 := positionDerivativeWeight_vanishes_outside_unit _
  have hup := q32_positionKernel_ae_support surface μ F planeKernel planeKernel_integrable
    planeKernel_smooth.continuous.measurable planeKernel_unitSupport (-δ) a K ha
  have htp := q32_positionKernel_ae_support surface μ F k (positionDerivativeWeight_integrable _) hk
    hUnit (-δ) a K ha
  have hZ := Lp.coeFn_smul δ⁻¹ (positionKernelAverage surface μ F k (-δ) a)
  have hS : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ C →
      positionSmoothing surface μ F δ a z = 0 ∧ q32TransverseSmooth surface μ F δ a z = 0 := by
    filter_upwards [hup,htp,hZ] with z hu hv hz hnot
    have hn : phaseProj surface z ∉ Metric.cthickening |(-δ)| K := by
      intro h
      apply hnot
      apply Metric.cthickening_mono _ K h
      rw [abs_neg,abs_of_pos hδ]
      exact hδ1
    refine ⟨hu hn,?_⟩
    change (δ⁻¹ • positionKernelAverage surface μ F k (-δ) a : PhaseL2 surface μ) z = 0
    rw [hz,Pi.smul_apply,hv hn,smul_zero]
  exact ⟨q32_safeSmoothed_one_axis surface μ F δ hδ R C a ht false hB hC.isClosed hS,
    q32_safeSmoothed_one_axis surface μ F δ hδ R C a ht true hB hC.isClosed hS⟩

#print axioms q32_safeSmoothingAxes
end Q32.FlatSurface.FourierParallel
