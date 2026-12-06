import Q32KernelRotation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Actual chart equality for one longitudinal and one polar displacement,
when the segment and its support fit the available ambient ball. -/
private theorem q32_shift_after_flow_chart (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (e : AuxFlatChart (RegularPart X sing)) (p : RegularPart X sing)
    (hp : p ∈ e.val.source) (θ : Direction) (δ t : ℝ)
    (hδ : 0 < δ) (ht : |t| < δ) (z : Plane) (hz : ‖z‖ ≤ 1)
    (hball : ∀ x : RegularPart X sing, x.val ∈ Metric.ball p.val (4*δ) → x ∈ e.val.source)
    (q : RegularPhase surface) (hq : q = auxDirectionMk surface.regularFlat e ⟨p,hp⟩ θ)
    (hg : q ∈ F.good)
    (hAz : fiberRotate surface.regularFlat (z.arg : Direction) (F.map t q) ∈ F.good)
    (hAy : fiberRotate surface.regularFlat (Complex.arg (z-(t/δ:ℝ):Plane) : Direction) q ∈ F.good) :
    positionShiftMap surface μ F ((-δ)*‖z‖) z.arg (F.map t q) =
      positionShiftMap surface μ F ((-δ)*‖z-(t/δ:ℝ)‖) (z-(t/δ:ℝ):Plane).arg q := by
  let y : Plane := z-(t/δ:ℝ)
  have hy : ‖y‖ ≤ 2 := by
    have h := (norm_sub_le z (((t/δ):ℝ) : ℂ))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hδ] at h
    exact h.trans (by linarith [(div_le_one hδ).2 ht.le])
  have hs : |(-δ)*‖z‖| ≤ δ := by
    rw [abs_mul,abs_neg,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right hδ.le hz
  have hsy : |(-δ)*‖y‖| ≤ 2*δ := by
    rw [abs_mul,abs_neg,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _),mul_comm 2 δ]
    exact mul_le_mul_of_nonneg_left hy hδ.le
  have hgood₀ : auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + ((1:Plane).arg : Direction)) ∈ F.good := by
    simpa [← hq] using hg
  obtain ⟨hp₁,hF⟩ := positionShiftMap_cartesian_auxChart surface μ F e p hp θ t (4*δ) 1
    (by simpa using ht.trans (by linarith : δ < 4*δ)) hball hgood₀
  simp only [norm_one,mul_one,Complex.arg_one,positionShiftMap_zero_angle,← hq] at hp₁ hF
  let x₁ := e.val p + t • directionVector θ
  let p₁ := e.val.symm x₁
  have h₁ : p₁ ∈ e.val.source := e.val.map_target hp₁
  have hF' : F.map t q = auxDirectionMk surface.regularFlat e ⟨p₁,h₁⟩ θ := hF
  have hx₁ : e.val p₁ = x₁ := e.val.right_inv hp₁
  have hd : dist p₁.val p.val ≤ |t| := by
    have h := (regularFlow_phaseProj_lipschitz surface μ F q).dist_le_mul t 0
    rw [F.zero] at h
    change dist (phaseProj surface (F.map t q)) (phaseProj surface q) ≤ (1:ℝ) * dist t 0 at h
    rw [hF',hq] at h
    simpa [phaseProj,Real.dist_eq] using h
  have hball₁ (w : RegularPart X sing) (hw : w.val ∈ Metric.ball p₁.val (4*δ-|t|)) :
      w ∈ e.val.source := by
    apply hball
    change dist w.val p₁.val < 4*δ-|t| at hw
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ p₁.val _) (by linarith))
  have hg₁ : auxDirectionMk surface.regularFlat e ⟨p₁,h₁⟩ (θ + (z.arg : Direction)) ∈ F.good := by
    rwa [← fiberRotate_auxMk,← hF']
  have hg₂ : auxDirectionMk surface.regularFlat e ⟨p,hp⟩ (θ + (y.arg : Direction)) ∈ F.good := by
    rwa [← fiberRotate_auxMk,← hq]
  obtain ⟨hleft,hleft'⟩ := positionShiftMap_cartesian_auxChart surface μ F e p₁ h₁ θ (-δ)
    (4*δ-|t|) z (by linarith) hball₁ hg₁
  obtain ⟨hright,hright'⟩ := positionShiftMap_cartesian_auxChart surface μ F e p hp θ (-δ)
    (4*δ) y (by linarith) hball hg₂
  have heq : e.val p₁ + (-δ) • (directionVector θ * z) =
      e.val p + (-δ) • (directionVector θ * y) := by
    rw [hx₁]
    simp only [x₁,y,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_div]
    field_simp [hδ.ne']
    <;> ring
  rw [hF',hq,hleft',hright']
  congr 2
  exact congrArg (fun x : Plane => e.val.symm x) heq

private theorem q32_shift_after_flow_supported (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ t : ℝ) (hδ : 0 < δ) (ht : |t| < δ) (a : PhaseL2 surface μ)
    (hcover : Q32SafeSmoothingCover surface μ δ a) (z : Plane) (hz : ‖z‖ ≤ 1) :
    koopman surface μ F t (positionShift surface μ F ((-δ)*‖z‖) z.arg a) =
      positionShift surface μ F ((-δ)*‖z-(t/δ:ℝ)‖) (z-(t/δ:ℝ):Plane).arg a := by
  letI : ProperSpace X := surface.proper
  obtain ⟨R,hR,ha,hcov⟩ := hcover
  let y : Plane := z-(t/δ:ℝ)
  let U := positionShiftMap surface μ F ((-δ)*‖z‖) z.arg
  let V := positionShiftMap surface μ F ((-δ)*‖y‖) y.arg
  let S := phaseProj surface ⁻¹' Metric.cthickening (2*δ) R
  have hy : ‖y‖ ≤ 2 := by
    have h := norm_sub_le z (((t/δ):ℝ) : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hδ] at h
    exact h.trans (by linarith [(div_le_one hδ).2 ht.le])
  have hs : |(-δ)*‖z‖| ≤ δ := by
    rw [abs_mul,abs_neg,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right hδ.le hz
  have hsy : |(-δ)*‖y‖| ≤ 2*δ := by
    rw [abs_mul,abs_neg,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _),mul_comm 2 δ]
    exact mul_le_mul_of_nonneg_left hy hδ.le
  have hU := positionShiftMap_measurePreserving surface μ F ((-δ)*‖z‖) z.arg
  have hV := positionShiftMap_measurePreserving surface μ F ((-δ)*‖y‖) y.arg
  have hg : ∀ᵐ q ∂μ.liouville, q ∈ F.good := F.good_conull
  have hAz := ((fiberRotate_measurePreserving surface.regularFlat μ (z.arg : Direction)).comp
    (F.preserving t)).quasiMeasurePreserving.tendsto_ae hg
  have hAy := (fiberRotate_measurePreserving surface.regularFlat μ (y.arg : Direction)).quasiMeasurePreserving.tendsto_ae hg
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (positionShift surface μ F ((-δ)*‖z‖) z.arg a)
      (F.preserving t),
    (F.preserving t).quasiMeasurePreserving.ae_eq_comp (positionShift_coe_ae surface μ F ((-δ)*‖z‖) z.arg a),
    positionShift_coe_ae surface μ F ((-δ)*‖y‖) y.arg a,
    (hU.comp (F.preserving t)).quasiMeasurePreserving.tendsto_ae ha,
    hV.quasiMeasurePreserving.tendsto_ae ha,hg,hAz,hAy]
    with q h₁ h₂ h₃ h₄ h₅ hq hqz hqy
  change koopman surface μ F t (positionShift surface μ F ((-δ)*‖z‖) z.arg a) q =
    positionShift surface μ F ((-δ)*‖z‖) z.arg a (F.map t q) at h₁
  change positionShift surface μ F ((-δ)*‖z‖) z.arg a (F.map t q) = a (U (F.map t q)) at h₂
  rw [h₁,h₂,h₃]
  by_cases hS : q ∈ S
  · obtain ⟨e,he⟩ := hcov (directionProj surface.regularFlat q) hS
    have hp : directionProj surface.regularFlat q ∈ e.val.source :=
      he _ (Metric.mem_ball_self (by positivity))
    let w := auxDirectionEquiv surface.regularFlat e ⟨q,hp⟩
    have hq' : auxDirectionMk surface.regularFlat e w.1 w.2 = q :=
      congrArg Subtype.val ((auxDirectionEquiv surface.regularFlat e).symm_apply_apply ⟨q,hp⟩)
    have hw : w.1.val = directionProj surface.regularFlat q :=
      auxDirectionEquiv_base surface.regularFlat e ⟨q,hp⟩
    exact congrArg (a : RegularPhase surface → ℂ)
      (q32_shift_after_flow_chart surface μ F e w.1 w.1.property w.2 δ t hδ ht z hz
        (fun p hp => he p (by simpa only [hw] using hp)) q hq'.symm hq hqz hqy)
  · have hnot (p : RegularPhase surface) (hp : dist (phaseProj surface p) (phaseProj surface q) ≤ 2*δ) :
        phaseProj surface p ∉ R := by
      intro hpR
      exact hS (Metric.mem_cthickening_of_dist_le _ _ _ R hpR (by rwa [dist_comm]))
    have hdist : dist (phaseProj surface (U (F.map t q))) (phaseProj surface q) ≤ 2*δ := by
      have hu := positionShiftMap_base_dist_le surface μ F ((-δ)*‖z‖) z.arg (F.map t q)
      have hF := (regularFlow_phaseProj_lipschitz surface μ F q).dist_le_mul t 0
      simp only [F.zero,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero] at hF
      exact (dist_triangle _ (phaseProj surface (F.map t q)) _).trans (by linarith)
    exact (h₄ (hnot _ hdist)).trans
      (h₅ (hnot _ ((positionShiftMap_base_dist_le surface μ F _ _ q).trans hsy))).symm

/-- Exact translation of the smoothing kernel by a small longitudinal
flow step. Outside the two-scale support both compositions vanish. -/
theorem q32_koopman_positionSmoothing_translate (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ t : ℝ) (hδ : 0 < δ) (ht : |t| < δ) (a : PhaseL2 surface μ)
    (hcover : Q32SafeSmoothingCover surface μ δ a) :
    koopman surface μ F t (positionSmoothing surface μ F δ a) =
      positionKernelAverage surface μ F (fun z => planeKernel (z+(t/δ:ℝ))) (-δ) a := by
  let U := (koopman surface μ F t).toContinuousLinearMap.restrictScalars ℝ
  unfold positionSmoothing positionKernelAverage
  change U (∫ z : Plane, planeKernel z • positionShift surface μ F ((-δ)*‖z‖) z.arg a) = _
  rw [← U.integral_comp_comm (positionKernel_integrable_orbit surface μ F
    planeKernel planeKernel_integrable (-δ) a)]
  let J (z : Plane) := planeKernel (z+(t/δ:ℝ)) • positionShift surface μ F ((-δ)*‖z‖) z.arg a
  have Jtr := integral_sub_right_eq_self (μ := (volume : Measure Plane)) J (((t/δ):ℝ):Plane)
  change _ = ∫ z,J z
  rw [← Jtr]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change U (planeKernel z • positionShift surface μ F ((-δ)*‖z‖) z.arg a) = J (z-(t/δ:ℝ))
    rw [map_smul]
    unfold J
    rw [sub_add_cancel]
    by_cases hz : ‖z‖ ≤ 1
    · exact congrArg (planeKernel z • ·)
        (q32_shift_after_flow_supported surface μ F δ t hδ ht a hcover z hz)
    · rw [planeKernel_unitSupport z (not_le.mp hz),zero_smul,zero_smul]

#print axioms q32_koopman_positionSmoothing_translate
end Q32.FlatSurface.FourierParallel
