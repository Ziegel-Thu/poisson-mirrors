import Q32SafeKernelAlgebra

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_positionDerivativeWeight_odd (v z : Plane) :
    positionDerivativeWeight v (-z) = -positionDerivativeWeight v z := by
  have hneg : (fun w : Plane => planeKernel (-w)) = planeKernel := by
    funext w
    exact planeKernel_radial _ _ (norm_neg _)
  have h := ((planeKernel_smooth.differentiable (by simp) (-z)).hasFDerivAt).comp z
    ((hasFDerivAt_id z).neg)
  change HasFDerivAt (fun w : Plane => planeKernel (-w)) _ z at h
  rw [hneg] at h
  have hh := congrArg (fun L : Plane →L[ℝ] ℝ => L v) h.fderiv
  change positionDerivativeWeight v z = _ at hh
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply,map_neg] at hh
  change positionDerivativeWeight v z = -positionDerivativeWeight v (-z) at hh
  linarith

private theorem q32_cartesian_reverse_supported (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (hcover : Q32SafeSmoothingCover surface μ δ a)
    (z : Plane) (hz : ‖z‖ ≤ 1) :
    positionShift surface μ F (δ*‖z‖) z.arg a =
      positionShift surface μ F ((-δ)*‖-z‖) (-z).arg a := by
  letI : ProperSpace X := surface.proper
  obtain ⟨R,_,ha,hcov⟩ := hcover
  let U := positionShiftMap surface μ F (δ*‖z‖) z.arg
  let V := positionShiftMap surface μ F ((-δ)*‖-z‖) (-z).arg
  let S := phaseProj surface ⁻¹' Metric.cthickening (2*δ) R
  have hs : |δ*‖z‖| ≤ δ := by rw [abs_mul,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _)]; exact mul_le_of_le_one_right hδ.le hz
  have ht : |(-δ)*‖-z‖| ≤ δ := by simpa [abs_mul,abs_of_nonneg (norm_nonneg _)] using hs
  have hg : ∀ᵐ q ∂μ.liouville, q ∈ F.good := F.good_conull
  have hgU := (fiberRotate_measurePreserving surface.regularFlat μ (z.arg : Direction)).quasiMeasurePreserving.tendsto_ae hg
  have hgV := (fiberRotate_measurePreserving surface.regularFlat μ ((-z).arg : Direction)).quasiMeasurePreserving.tendsto_ae hg
  have hU := positionShiftMap_measurePreserving surface μ F (δ*‖z‖) z.arg
  have hV := positionShiftMap_measurePreserving surface μ F ((-δ)*‖-z‖) (-z).arg
  apply Lp.ext
  filter_upwards [positionShift_coe_ae surface μ F (δ*‖z‖) z.arg a,
    positionShift_coe_ae surface μ F ((-δ)*‖-z‖) (-z).arg a,
    hgU,hgV,hU.quasiMeasurePreserving.tendsto_ae ha,hV.quasiMeasurePreserving.tendsto_ae ha]
    with q h1 h2 hu hv hs₁ hs₂
  rw [h1,h2]
  by_cases hq : q ∈ S
  · let p := directionProj surface.regularFlat q
    obtain ⟨e,he⟩ := hcov p hq
    have hp : p ∈ e.val.source := he p (Metric.mem_ball_self (by positivity))
    let w := auxDirectionEquiv surface.regularFlat e ⟨q,hp⟩
    have qeq : auxDirectionMk surface.regularFlat e w.1 w.2 = q :=
      congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat e).symm_apply_apply ⟨q,hp⟩)
    have hw : w.1.val = p := auxDirectionEquiv_base surface.regularFlat e ⟨q,hp⟩
    have hhball (r : RegularPart X sing) (hr : r.val ∈ Metric.ball w.1.val.val (4*δ)) : r ∈ e.val.source := by
      apply he
      simpa only [hw] using hr
    have hu' : auxDirectionMk surface.regularFlat e w.1 (w.2 + (z.arg : Direction)) ∈ F.good := by
      rwa [← fiberRotate_auxMk,qeq]
    have hv' : auxDirectionMk surface.regularFlat e w.1 (w.2 + ((-z).arg : Direction)) ∈ F.good := by
      rwa [← fiberRotate_auxMk,qeq]
    obtain ⟨_,hUeq⟩ := positionShiftMap_cartesian_auxChart surface μ F e w.1 w.1.property w.2 δ (4*δ)
      z (by linarith) hhball hu'
    obtain ⟨_,hVeq⟩ := positionShiftMap_cartesian_auxChart surface μ F e w.1 w.1.property w.2 (-δ) (4*δ)
      (-z) (by linarith) hhball hv'
    rw [qeq] at hUeq hVeq
    rw [hUeq,hVeq]
    congr 2
    simp only [mul_neg,neg_smul,smul_neg,neg_neg]
  · have hnot (p : RegularPhase surface) (hp : dist (phaseProj surface p) (phaseProj surface q) ≤ δ) :
        phaseProj surface p ∉ R := by
      intro hpR
      exact hq (Metric.mem_cthickening_of_dist_le _ _ _ R hpR (by rw [dist_comm]; linarith))
    exact (hs₁ (hnot (U q) ((positionShiftMap_base_dist_le _ _ _ _ _ _).trans hs))).trans
      (hs₂ (hnot (V q) ((positionShiftMap_base_dist_le _ _ _ _ _ _).trans ht))).symm

theorem q32_odd_kernel_signed_reversal (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (hcover : Q32SafeSmoothingCover surface μ δ a)
    (k : Plane → ℝ) (hku : ∀ z, 1 < ‖z‖ → k z = 0)
    (ho : ∀ z, k (-z) = -k z) :
    positionKernelAverage surface μ F k δ a =
      -positionKernelAverage surface μ F k (-δ) a := by
  unfold positionKernelAverage
  rw [← integral_neg_eq_self (fun z : Plane => k z • positionShift surface μ F (δ*‖z‖) z.arg a),
    ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [ho,neg_smul]
    by_cases hz : ‖z‖ ≤ 1
    · have h := q32_cartesian_reverse_supported surface μ F δ hδ a hcover (-z)
        (by simpa using hz)
      simpa only [neg_neg] using congrArg (fun w : PhaseL2 surface μ => -(k z • w)) h
    · simp [hku z (not_le.mp hz)]

#print axioms q32_positionDerivativeWeight_odd
#print axioms q32_odd_kernel_signed_reversal
end Q32.FlatSurface.FourierParallel
