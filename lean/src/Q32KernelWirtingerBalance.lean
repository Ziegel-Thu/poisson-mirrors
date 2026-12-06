import Q32KernelSkewOnSupport

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_supported_odd_kernels_real_cross (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (ha : Q32SafeSmoothingCover surface μ δ a)
    (k l : Plane → ℝ) (hk : Integrable k volume) (hl : Integrable l volume)
    (hku : ∀ z, 1 < ‖z‖ → k z = 0) (hlu : ∀ z, 1 < ‖z‖ → l z = 0)
    (hko : ∀ z, k (-z) = -k z) (hlo : ∀ z, l (-z) = -l z) :
    let u := positionKernelAverage surface μ F k (-δ) a
    let v := positionKernelAverage surface μ F l (-δ) a
    inner ℂ u v = inner ℂ v u := by
  let K := positionKernelOperator surface μ F k hk (-δ)
  let L := positionKernelOperator surface μ F l hl (-δ)
  let K' := positionKernelOperator surface μ F k hk δ
  let L' := positionKernelOperator surface μ F l hl δ
  have hn : |(-δ)| ≤ δ := by rw [abs_neg,abs_of_pos hδ]
  have hp : |δ| ≤ δ := by rw [abs_of_pos hδ]
  have hl' : L' (K a) = K (L' a) :=
    q32_supported_kernels_commute surface μ F δ hδ a ha δ (-δ) hp hn l k hl hk hlu hku
  have hk' : K' (L a) = L (K' a) :=
    q32_supported_kernels_commute surface μ F δ hδ a ha δ (-δ) hp hn k l hk hl hku hlu
  have hkl : K (L a) = L (K a) :=
    q32_supported_kernels_commute surface μ F δ hδ a ha (-δ) (-δ) hn hn k l hk hl hku hlu
  have hkodd : K' a = -(K a) := q32_odd_kernel_signed_reversal surface μ F δ hδ a ha k hku hko
  have hlodd : L' a = -(L a) := q32_odd_kernel_signed_reversal surface μ F δ hδ a ha l hlu hlo
  change inner ℂ (K a) (L a) = inner ℂ (L a) (K a)
  calc
    _ = inner ℂ (L' (K a)) a := by
      simpa only [positionKernelOperator_apply,K,L,K',L',neg_neg] using
        positionKernelAverage_inner surface μ F l hl (-δ) a (K a)
    _ = inner ℂ (K (L' a)) a := by rw [hl']
    _ = inner ℂ (L (K' a)) a := by rw [hlodd,hkodd,map_neg,map_neg,hkl]
    _ = inner ℂ (K' (L a)) a := by rw [hk']
    _ = _ := by
      symm
      simpa only [positionKernelOperator_apply,K,L,K',L',neg_neg] using
        positionKernelAverage_inner surface μ F k hk (-δ) a (L a)

private theorem q32_norm_wirtinger_of_real_cross {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (u v : V) (h : inner ℂ u v = inner ℂ v u) :
    ‖(2 : ℂ)⁻¹ • (u - Complex.I • v)‖ = ‖(2 : ℂ)⁻¹ • (u + Complex.I • v)‖ := by
  rw [norm_smul,norm_smul]
  congr 1
  have hc : starRingEnd ℂ (inner ℂ u v) = inner ℂ u v :=
    (inner_conj_symm _ _).trans h.symm
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  have hzero : (RCLike.re (inner ℂ u (Complex.I • v))) = 0 := by
    change (inner ℂ u (Complex.I • v)).re = 0
    rw [inner_smul_right,Complex.mul_re,Complex.I_re,Complex.I_im]
    linarith
  have hsq : ‖u - Complex.I • v‖ ^ 2 = ‖u + Complex.I • v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hzero]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

def q32LongitudinalSmooth (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (a : PhaseL2 surface μ) : PhaseL2 surface μ :=
  δ⁻¹ • positionKernelAverage surface μ F (positionDerivativeWeight 1) (-δ) a

theorem q32_supported_kernel_wirtinger_balance (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (hδ : 0 < δ) (a : PhaseL2 surface μ) (ha : Q32SafeSmoothingCover surface μ δ a) :
    ‖(2 : ℂ)⁻¹ • (q32LongitudinalSmooth surface μ F δ a -
      Complex.I • q32TransverseSmooth surface μ F δ a)‖ =
    ‖(2 : ℂ)⁻¹ • (q32LongitudinalSmooth surface μ F δ a +
      Complex.I • q32TransverseSmooth surface μ F δ a)‖ := by
  apply q32_norm_wirtinger_of_real_cross
  have h := q32_supported_odd_kernels_real_cross surface μ F δ hδ a ha
    (positionDerivativeWeight 1) (positionDerivativeWeight Complex.I)
    (positionDerivativeWeight_integrable _) (positionDerivativeWeight_integrable _)
    (positionDerivativeWeight_vanishes_outside_unit _) (positionDerivativeWeight_vanishes_outside_unit _)
    (q32_positionDerivativeWeight_odd _) (q32_positionDerivativeWeight_odd _)
  simp only [q32LongitudinalSmooth,q32TransverseSmooth,inner_smul_left_eq_smul,
    inner_smul_right_eq_smul,h]

theorem q32_angularProjection_safe_cover (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (δ : ℝ) (a : PhaseL2 surface μ) (j : ℤ)
    (ha : Q32SafeSmoothingCover surface μ δ a) :
    Q32SafeSmoothingCover surface μ δ (angularProjection surface μ j a) := by
  letI : ProperSpace X := surface.proper
  obtain ⟨R,hR,ha,hcov⟩ := ha
  let S := phaseProj surface ⁻¹' R
  have hS : MeasurableSet S := hR.isClosed.measurableSet.preimage
    (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
  refine ⟨R,hR,?_,hcov⟩
  apply integral_mem_supportedL2 μ.liouville S hS _ _
    (angularProjection_integrable surface μ j a)
  exact Eventually.of_forall fun θ => by
    change ∀ᵐ q ∂μ.liouville, q ∉ S →
      (fourier (-j) θ • angularPullback surface μ θ a : PhaseL2 surface μ) q = 0
    filter_upwards [Lp.coeFn_smul (fourier (-j) θ) (angularPullback surface μ θ a),
      Lp.coeFn_compMeasurePreserving a (fiberRotate_measurePreserving surface.regularFlat μ θ),
      (fiberRotate_measurePreserving surface.regularFlat μ θ).quasiMeasurePreserving.tendsto_ae ha]
      with q h1 h2 h3 hq
    change angularPullback surface μ θ a q = a (fiberRotate surface.regularFlat θ q) at h2
    have hz : phaseProj surface (fiberRotate surface.regularFlat θ q) ∉ R := by simpa [phaseProj] using (show phaseProj surface q ∉ R from hq)
    simp only [h1,Pi.smul_apply,h2,h3 hz,smul_zero]

/-- Agreement of the projected global derivatives with derivatives of the
smoothed raw mode suffices for Stokes balance through kernel commutation. -/
def Q32FixedScaleModeKernelAgreementLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (δ : ℝ) (a Xh : PhaseL2 surface μ), 0 < δ →
    Q32SafeSmoothingCover surface μ δ a →
    HasDerivAt (fun t : ℝ => koopman surface μ F t (positionSmoothing surface μ F δ a)) Xh 0 →
    ∀ j,
      let u := q32LongitudinalSmooth surface μ F δ (angularProjection surface μ j a)
      let v := q32TransverseSmooth surface μ F δ (angularProjection surface μ j a)
      let Yh := q32TransverseSmooth surface μ F δ a
      q32ProjectedPlus surface μ Xh Yh j = (2 : ℂ)⁻¹ • (u - Complex.I • v) ∧
      q32ProjectedMinus surface μ Xh Yh j = (2 : ℂ)⁻¹ • (u + Complex.I • v)

theorem q32_fixedScaleStokes_of_kernelAgreement (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (h : Q32FixedScaleModeKernelAgreementLeaf surface μ F) : Q32FixedScaleStokesLeaf surface μ F := by
  intro δ a Xh hδ hcover hx j
  obtain ⟨hp,hb⟩ := h δ a Xh hδ hcover hx j
  rw [hp,hb]
  exact q32_supported_kernel_wirtinger_balance surface μ F δ hδ _
    (q32_angularProjection_safe_cover surface μ δ a j hcover)

#print axioms q32_supported_odd_kernels_real_cross
#print axioms q32_supported_kernel_wirtinger_balance
#print axioms q32_angularProjection_safe_cover
#print axioms q32_fixedScaleStokes_of_kernelAgreement
end Q32.FlatSurface.FourierParallel
