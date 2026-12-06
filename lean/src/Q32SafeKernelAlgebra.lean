import Q32ModalAssembly

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_two_shifts_move_at_most (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (s t α β : ℝ) (q : RegularPhase surface) :
    dist (phaseProj surface (positionShiftMap surface μ F s α
      (positionShiftMap surface μ F t β q))) (phaseProj surface q) ≤ |s|+|t| := by
  let p := positionShiftMap surface μ F t β q
  exact (dist_triangle _ (phaseProj surface p) _).trans (add_le_add
    (positionShiftMap_base_dist_le surface μ F s α p)
    (positionShiftMap_base_dist_le surface μ F t β q))

theorem q32_supported_shifts_commute (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ)
    (hcover : Q32SafeSmoothingCover surface μ δ a) (s t α β : ℝ) (hs : |s| ≤ δ) (ht : |t| ≤ δ) :
    positionShift surface μ F s α (positionShift surface μ F t β a) =
      positionShift surface μ F t β (positionShift surface μ F s α a) := by
  obtain ⟨R,hR,ha,hcov⟩ := hcover
  let S := phaseProj surface ⁻¹' Metric.cthickening (2*δ) R
  let U := positionShiftMap surface μ F s α
  let V := positionShiftMap surface μ F t β
  have hU := positionShiftMap_measurePreserving surface μ F s α
  have hV := positionShiftMap_measurePreserving surface μ F t β
  have hc := positionShiftMap_commute_ae_on_safeSet surface μ F S s t α β (4*δ)
    (by linarith) (fun q hq => hcov (directionProj surface.regularFlat q) hq)
  apply Lp.ext
  filter_upwards [positionShift_coe_ae surface μ F s α (positionShift surface μ F t β a),
    positionShift_coe_ae surface μ F t β (positionShift surface μ F s α a),
    hU.quasiMeasurePreserving.ae_eq_comp (positionShift_coe_ae surface μ F t β a),
    hV.quasiMeasurePreserving.ae_eq_comp (positionShift_coe_ae surface μ F s α a),
    (hV.comp hU).quasiMeasurePreserving.tendsto_ae ha,(hU.comp hV).quasiMeasurePreserving.tendsto_ae ha,hc]
    with q h1 h2 h3 h4 h5 h6 hq
  change positionShift surface μ F t β a (U q) = a (V (U q)) at h3
  change positionShift surface μ F s α a (V q) = a (U (V q)) at h4
  rw [h1,h2,h3,h4]
  by_cases hS : q ∈ S
  · exact congrArg (a : RegularPhase surface → ℂ) (hq hS)
  · have hnot (p : RegularPhase surface) (hp : dist (phaseProj surface p) (phaseProj surface q) ≤ 2*δ) :
        phaseProj surface p ∉ R := by
      intro hpR
      apply hS
      exact Metric.mem_cthickening_of_dist_le _ _ _ R hpR (by rwa [dist_comm])
    exact (h5 (hnot (V (U q)) ((q32_two_shifts_move_at_most surface μ F t s β α q).trans (by linarith)))).trans
      (h6 (hnot (U (V q)) ((q32_two_shifts_move_at_most surface μ F s t α β q).trans (by linarith)))).symm

private theorem q32_supported_one_shift_kernel_commute (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (hcover : Q32SafeSmoothingCover surface μ δ a)
    (d : ℝ) (hd : |d| ≤ δ) (k : Plane → ℝ) (hk : Integrable k volume)
    (hku : ∀ z, 1 < ‖z‖ → k z = 0) (t β : ℝ) (ht : |t| ≤ δ) :
    positionShift surface μ F t β (positionKernelAverage surface μ F k d a) =
      positionKernelAverage surface μ F k d (positionShift surface μ F t β a) := by
  let U := (positionShift surface μ F t β).toContinuousLinearMap.restrictScalars ℝ
  unfold positionKernelAverage
  change U (∫ z : Plane, k z • positionShift surface μ F (d*‖z‖) z.arg a) = _
  rw [← U.integral_comp_comm (positionKernel_integrable_orbit surface μ F k hk d a)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change U (k z • positionShift surface μ F (d*‖z‖) z.arg a) = _
    rw [U.map_smul]
    change k z • positionShift surface μ F t β (positionShift surface μ F (d*‖z‖) z.arg a) =
      k z • positionShift surface μ F (d*‖z‖) z.arg (positionShift surface μ F t β a)
    by_cases hz : ‖z‖ ≤ 1
    · have hs : |d*‖z‖| ≤ δ := by
        rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hd
      rw [q32_supported_shifts_commute surface μ F δ hδ a hcover t (d*‖z‖) β z.arg ht hs]
    · rw [hku z (not_le.mp hz),zero_smul,zero_smul]

theorem q32_supported_kernels_commute (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (hcover : Q32SafeSmoothingCover surface μ δ a)
    (d e : ℝ) (hd : |d| ≤ δ) (he : |e| ≤ δ) (k l : Plane → ℝ)
    (hk : Integrable k volume) (hl : Integrable l volume)
    (hku : ∀ z, 1 < ‖z‖ → k z = 0) (hlu : ∀ z, 1 < ‖z‖ → l z = 0) :
    positionKernelAverage surface μ F k d (positionKernelAverage surface μ F l e a) =
      positionKernelAverage surface μ F l e (positionKernelAverage surface μ F k d a) := by
  let K := positionKernelOperator surface μ F k hk d
  change K (∫ z : Plane, l z • positionShift surface μ F (e*‖z‖) z.arg a) = _
  rw [← K.integral_comp_comm (positionKernel_integrable_orbit surface μ F l hl e a)]
  unfold positionKernelAverage
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change K (l z • positionShift surface μ F (e*‖z‖) z.arg a) = _
    rw [K.map_smul]
    change l z • positionKernelAverage surface μ F k d (positionShift surface μ F (e*‖z‖) z.arg a) =
      l z • positionShift surface μ F (e*‖z‖) z.arg (positionKernelAverage surface μ F k d a)
    by_cases hz : ‖z‖ ≤ 1
    · have ht : |e*‖z‖| ≤ δ := by
        rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans he
      exact congrArg (l z • ·) (q32_supported_one_shift_kernel_commute surface μ F δ hδ a hcover
        d hd k hk hku (e*‖z‖) z.arg ht).symm
    · rw [hlu z (not_le.mp hz),zero_smul,zero_smul]

#print axioms q32_supported_shifts_commute
#print axioms q32_supported_kernels_commute
end Q32.FlatSurface.FourierParallel
