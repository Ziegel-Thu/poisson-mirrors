import ParallelWeakLocalApprox
import ParallelWeakLocalSmooth
import ParallelWeakLocalGluing

/-!
# Weakly parallel functions on an open planar domain

The two actual coordinate weak equations give a locally constant a.e.
representative. Mollifier tests stay strictly inside the domain. The indicator
extension is used only to obtain a global L² input, never a global weak equation.
Selected proof blocks adapt ../lean/src/AnalysisLocalWeakZeroRepresentative.lean.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Q32.FlatSurface.ParallelWeakLocal

theorem hasWeakDerivOn_congr_ae (Ω : Set Plane) (v : Plane)
    (f g f' g' : Plane → ℂ) (hw : HasWeakDerivOn Ω v f g)
    (hf : f =ᵐ[(volume : Measure Plane).restrict Ω] f')
    (hg : g =ᵐ[(volume : Measure Plane).restrict Ω] g') :
    HasWeakDerivOn Ω v f' g' := by
  refine ⟨hw.1.congr hf, hw.2.1.congr hg, ?_⟩
  intro φ hs hc hsub
  have h₁ : (∫ z in Ω, (fderiv ℝ φ z) v • f z) =
      ∫ z in Ω, (fderiv ℝ φ z) v • f' z := by
    apply integral_congr_ae
    filter_upwards [hf] with z hz
    rw [hz]
  have h₂ : (∫ z in Ω, φ z • g z) = ∫ z in Ω, φ z • g' z := by
    apply integral_congr_ae
    filter_upwards [hg] with z hz
    rw [hz]
  rw [← h₁, ← h₂]
  exact hw.2.2 φ hs hc hsub

/-- Only the compactly supported test product is restricted; no weak
boundary condition on the source function is used. -/
theorem integral_planeInterior_smul (Ω : Set Plane) (_hΩ : IsOpen Ω) (u : Plane → ℂ)
    (q : Plane → ℝ) (hqs : tsupport q ⊆ Ω) :
    (∫ z : Plane, q z • u z) = ∫ z in Ω, q z • u z := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hzq : z ∉ tsupport q := fun h => hz (hqs h)
  simp [image_eq_zero_of_notMem_tsupport hzq]

theorem weakZero_smooth_inner (Ω : Set ℂ) (hΩ : IsOpen Ω) (F : ℂ → ℂ)
    (hF : MemLp F 2 (volume : Measure ℂ)) (v : ℂ)
    (hw : HasWeakDerivOn Ω v F (fun _ => 0))
    (δ : ℝ) (hδ : 0 < δ) (z : ℂ) (hz : Metric.closedBall z δ ⊆ Ω) :
    (fderiv ℝ (planeSmooth δ F) z) v = 0 := by
  let φ : ℂ → ℝ := fun y => planeKernelScaled δ (z - y)
  have hφ : ContDiff ℝ ∞ φ := planeKernelScaled_test_smooth δ hδ z
  have hφc : HasCompactSupport φ := planeKernelScaled_test_compact δ hδ z
  have hφs : tsupport φ ⊆ Ω := by
    change tsupport ((planeKernelScaled δ) ∘ (Homeomorph.subLeft z)) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro y hy
    change z - y ∈ tsupport (planeKernelScaled δ) at hy
    apply hz
    have hk := planeKernelScaled_tsupport δ hδ hy
    have hk' : ‖z - y‖ ≤ δ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hk
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev y z]
    exact hk'
  have htest := hw.2.2 φ hφ hφc hφs
  simp only [smul_zero, integral_zero, neg_zero] at htest
  have hglobal : (∫ y : ℂ, (fderiv ℝ φ y) v • F y) = 0 :=
    (integral_planeInterior_smul Ω hΩ F _
      ((tsupport_fderiv_apply_subset ℝ v).trans hφs)).trans htest
  dsimp only [φ] at hglobal
  simp_rw [planeKernelScaled_test_fderiv δ hδ z, neg_smul, integral_neg] at hglobal
  rw [← planeSmoothDeriv_eq_fderiv δ hδ v F hF z]
  unfold planeSmoothDeriv
  rw [← integral_sub_left_eq_self
    (fun y : ℂ => planeKernelDerivScaled δ v y • F (z - y)) volume z]
  simpa only [sub_sub_cancel] using (neg_eq_zero.mp hglobal)

theorem weakZero_smooth_constant (F : ℂ → ℂ)
    (hF : MemLp F 2 (volume : Measure ℂ)) (δ : ℝ) (hδ : 0 < δ)
    (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hx : ∀ z ∈ Metric.ball x r, (fderiv ℝ (planeSmooth δ F) z) 1 = 0)
    (hy : ∀ z ∈ Metric.ball x r, (fderiv ℝ (planeSmooth δ F) z) Complex.I = 0) :
    ∃ c : ℂ, ∀ z ∈ Metric.ball x r, planeSmooth δ F z = c := by
  have hd : Differentiable ℝ (planeSmooth δ F) :=
    (contDiff_planeSmooth δ hδ F hF).differentiable (by simp)
  have hz : ∀ z ∈ Metric.ball x r, fderiv ℝ (planeSmooth δ F) z = 0 := by
    intro z hz
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im v).symm
    rw [hv, map_add, map_smul, map_smul, hx z hz, hy z hz]
    simp
  exact Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball x r).isPreconnected hd.differentiableOn hz

theorem weakZero_constant_limit (F : ℂ → ℂ)
    (hF : MemLp F 2 (volume : Measure ℂ)) (x : ℂ) (r : ℝ) (hr : 0 < r)
    (hc : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ c : ℂ,
      ∀ z ∈ Metric.ball x r, planeSmooth δ F z = c) :
    ∃ c : ℂ, F =ᵐ[(volume : Measure ℂ).restrict (Metric.ball x r)] (fun _ => c) := by
  classical
  let μ : Measure ℂ := (volume : Measure ℂ).restrict (Metric.ball x r)
  have hμfin : (volume : Measure ℂ) (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hμpos : 0 < (volume : Measure ℂ) (Metric.ball x r) :=
    Metric.measure_ball_pos volume x hr
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hμfin
  letI : NeZero μ := ⟨by
    intro h
    have : μ Set.univ = 0 := by rw [h]; simp
    have : (volume : Measure ℂ) (Metric.ball x r) = 0 := by
      simpa [μ] using this
    exact hμpos.ne' this⟩
  have hFr : MemLp F 2 μ := hF.mono_measure Measure.restrict_le_self
  let g : ℝ → ℂ → ℂ := fun δ => if 0 < δ then planeSmooth δ F else fun _ => 0
  have hg : ∀ δ, MemLp (g δ) 2 μ := by
    intro δ
    dsimp [g]
    split_ifs with hδ
    · exact (memLp_planeSmooth δ hδ F hF).mono_measure Measure.restrict_le_self
    · exact MemLp.zero'
  have hrestrict : Tendsto
      (fun δ : ℝ => eLpNorm (fun z => planeSmooth δ F z - F z) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_planeSmooth_L2 F hF) (fun _ => bot_le)
      (fun δ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hgconv : Tendsto (fun δ : ℝ => eLpNorm (g δ - F) 2 μ) (𝓝[>] 0) (𝓝 0) := by
    apply hrestrict.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    change 0 < δ at hδ
    simp [g, hδ, Pi.sub_def]
  have hlp : Tendsto (fun δ : ℝ => (hg δ).toLp (g δ)) (𝓝[>] 0) (𝓝 (hFr.toLp F)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg F hFr).mpr hgconv
  let C : Submodule ℂ (Lp ℂ 2 μ) := (Lp.constₗ 2 μ ℂ).range
  have hclosed : IsClosed (C : Set (Lp ℂ 2 μ)) := Submodule.closed_of_finiteDimensional C
  have hmem : ∀ᶠ δ : ℝ in 𝓝[>] 0, (hg δ).toLp (g δ) ∈ C := by
    filter_upwards [hc, self_mem_nhdsWithin] with δ hδc hδ
    obtain ⟨c, hcδ⟩ := hδc
    refine ⟨c, ?_⟩
    change Lp.const 2 μ c = (hg δ).toLp (g δ)
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 μ c, (hg δ).coeFn_toLp,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz1 hz2 hzball
    change 0 < δ at hδ
    calc
      (Lp.const 2 μ c) z = c := hz1
      _ = g δ z := by simp [g, hδ, hcδ z hzball]
      _ = ((hg δ).toLp (g δ)) z := hz2.symm
  have hFmem : hFr.toLp F ∈ C := hclosed.mem_of_tendsto hlp hmem
  obtain ⟨c, hc⟩ := hFmem
  refine ⟨c, ?_⟩
  change Lp.const 2 μ c = hFr.toLp F at hc
  filter_upwards [(hFr.coeFn_toLp), Lp.coeFn_const 2 μ c] with z hz1 hz2
  rw [hc] at hz2
  exact hz1.symm.trans hz2

theorem weakZero_local_ae_constant (Ω : Set ℂ) (hΩ : IsOpen Ω) (f : ℂ → ℂ)
    (hf : MemLp f 2 ((volume : Measure ℂ).restrict Ω))
    (hparallel : WeaklyParallelOn Ω f) (x : ℂ) (hxΩ : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ c : ℂ, f =ᵐ[(volume : Measure ℂ).restrict (Metric.ball x r)] (fun _ => c) := by
  classical
  have hx := hparallel.1
  have hy := hparallel.2
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrΩ : Metric.ball x r ⊆ Ω :=
    (Metric.ball_subset_ball (le_of_lt hrR)).trans hRΩ
  let F : ℂ → ℂ := Ω.indicator f
  have hF : MemLp F 2 (volume : Measure ℂ) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).2 hf
  have hfF : f =ᵐ[(volume : Measure ℂ).restrict Ω] F := by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with z hz
    simp [F, hz]
  have hwx : HasWeakDerivOn Ω 1 F (fun _ => 0) :=
    hasWeakDerivOn_congr_ae Ω 1 f (fun _ => 0) F (fun _ => 0) hx hfF (Filter.EventuallyEq.rfl)
  have hwy : HasWeakDerivOn Ω Complex.I F (fun _ => 0) :=
    hasWeakDerivOn_congr_ae Ω Complex.I f (fun _ => 0) F (fun _ => 0) hy hfF (Filter.EventuallyEq.rfl)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r :=
    nhdsWithin_le_nhds (eventually_lt_nhds hr)
  have hc : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ c : ℂ,
      ∀ z ∈ Metric.ball x r, planeSmooth δ F z = c := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδr
    have hδpos : 0 < δ := hδ
    have hsupport (z : ℂ) (hz : z ∈ Metric.ball x r) :
        Metric.closedBall z δ ⊆ Ω := by
      intro w hw
      apply hRΩ
      rw [Metric.mem_ball] at hz ⊢
      rw [Metric.mem_closedBall] at hw
      have hdist := dist_triangle w z x
      dsimp [r] at hz hδr
      linarith
    apply weakZero_smooth_constant F hF δ hδpos x r hr
    · intro z hz
      exact weakZero_smooth_inner Ω hΩ F hF 1 hwx δ hδpos z (hsupport z hz)
    · intro z hz
      exact weakZero_smooth_inner Ω hΩ F hF Complex.I hwy δ hδpos z (hsupport z hz)
  obtain ⟨c, hc⟩ := weakZero_constant_limit F hF x r hr hc
  refine ⟨r, hr, hrΩ, c, ?_⟩
  have hfF' : f =ᵐ[(volume : Measure ℂ).restrict (Metric.ball x r)] F :=
    ae_mono (Measure.restrict_mono hrΩ le_rfl) hfF
  filter_upwards [hfF', hc] with z hz₁ hz₂
  exact hz₁.trans hz₂

theorem plane_weaklyParallel_locallyConstant_representative
    (U : Set Plane) (hU : IsOpen U) (F : Plane → ℂ)
    (hF : MemLp F 2 ((volume : Measure Plane).restrict U))
    (hparallel : WeaklyParallelOn U F) :
    ∃ a : Plane → ℂ, F =ᵐ[(volume : Measure Plane).restrict U] a ∧
      ∀ x ∈ U, ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, a y = a x := by
  exact weakZero_glue_constants U hU F (weakZero_local_ae_constant U hU F hF hparallel)

#print axioms planeKernelScaled_integral
#print axioms memLp_planeSmooth
#print axioms tendsto_planeSmooth_L2
#print axioms planeSmoothDeriv_eq_fderiv
#print axioms weakZero_smooth_inner
#print axioms weakZero_smooth_constant
#print axioms weakZero_constant_limit
#print axioms weakZero_local_ae_constant
#print axioms weakZero_glue_constants
#print axioms plane_weaklyParallel_locallyConstant_representative

end Q32.FlatSurface.ParallelWeakLocal
