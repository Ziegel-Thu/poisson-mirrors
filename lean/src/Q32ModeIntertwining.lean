import Q32KernelRotation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private def q32KernelComplexOperator (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (δ : ℝ) : PhaseL2 surface μ →L[ℂ] PhaseL2 surface μ := by
  let L : PhaseL2 surface μ →ₗ[ℂ] PhaseL2 surface μ :=
    { toFun := positionKernelAverage surface μ F k δ
      map_add' := (positionKernelOperator surface μ F k hk δ).map_add
      map_smul' := by
        intro c a
        unfold positionKernelAverage
        simp_rw [map_smul,smul_comm (k _) c,integral_smul,RingHom.id_apply] }
  exact L.mkContinuous _ (positionKernelAverage_norm_le surface μ F k hk δ)

private def q32AxisComplexOperator (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (v : Plane) : PhaseL2 surface μ →L[ℂ] PhaseL2 surface μ :=
  (δ⁻¹ : ℂ) • q32KernelComplexOperator surface μ F (positionDerivativeWeight v)
    (positionDerivativeWeight_integrable v) (-δ)

@[simp] private theorem q32AxisComplexOperator_apply (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (v : Plane) (a : PhaseL2 surface μ) :
    q32AxisComplexOperator surface μ F δ v a = q32AxisSmooth surface μ F δ v a := by
  simp only [q32AxisComplexOperator,q32AxisSmooth,ContinuousLinearMap.smul_apply]
  rw [← Complex.ofReal_inv]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (δ⁻¹) _).symm

private theorem q32_axis_add (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (u v : Plane) (a : PhaseL2 surface μ) :
    q32AxisSmooth surface μ F δ (u+v) a =
      q32AxisSmooth surface μ F δ u a + q32AxisSmooth surface μ F δ v a := by
  have hi (v : Plane) := positionKernel_integrable_orbit surface μ F (positionDerivativeWeight v)
    (positionDerivativeWeight_integrable v) (-δ) a
  unfold q32AxisSmooth positionKernelAverage
  have heq (z : Plane) : positionDerivativeWeight (u+v) z =
      positionDerivativeWeight u z + positionDerivativeWeight v z :=
    (fderiv ℝ planeKernel z).map_add u v
  simp_rw [heq,add_smul]
  rw [integral_add (hi u) (hi v),smul_add]

private theorem q32_axis_real_smul (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ c : ℝ) (u : Plane) (a : PhaseL2 surface μ) :
    q32AxisSmooth surface μ F δ (c • u) a = c • q32AxisSmooth surface μ F δ u a := by
  simp only [q32AxisSmooth,positionKernelAverage,positionDerivativeWeight,map_smul]
  simp_rw [smul_assoc,integral_smul]
  exact smul_comm _ _ _

private def q32SignedAxisOperator (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (σ : ℝ) : PhaseL2 surface μ →L[ℂ] PhaseL2 surface μ :=
  (2 : ℂ)⁻¹ • (q32AxisComplexOperator surface μ F δ 1 -
    ((σ:ℂ)*Complex.I) • q32AxisComplexOperator surface μ F δ Complex.I)

private theorem q32_signed_axis_eigen (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) (γ : Direction) (a : PhaseL2 surface μ) :
    angularPullback surface μ γ (q32SignedAxisOperator surface μ F δ s a) =
      fourier s γ • q32SignedAxisOperator surface μ F δ s (angularPullback surface μ γ a) := by
  let A := angularPullback surface μ γ a
  let Xh := q32AxisSmooth surface μ F δ 1 A
  let Yh := q32AxisSmooth surface μ F δ Complex.I A
  have hu : directionVector γ * (1:Plane) = γ.cos • (1:Plane) + γ.sin • Complex.I := by
    simp [directionVector,Real.Angle.coe_toCircle,Complex.real_smul]
  have hv : directionVector γ * Complex.I = (-γ.sin) • (1:Plane) + γ.cos • Complex.I := by
    simp only [directionVector,Real.Angle.coe_toCircle,Complex.real_smul,Complex.ofReal_neg,mul_one]
    rw [add_mul,mul_assoc,Complex.I_mul_I,mul_neg_one]
    ring
  simp only [q32SignedAxisOperator,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,q32AxisComplexOperator_apply,map_smul,map_sub,
    q32_axisSmooth_rotation,hu,hv,q32_axis_add,q32_axis_real_smul]
  change (2:ℂ)⁻¹ • (γ.cos • Xh + γ.sin • Yh -
      (((s:ℝ):ℂ)*Complex.I) • ((-γ.sin) • Xh + γ.cos • Yh)) =
      fourier s γ • ((2:ℂ)⁻¹ • (Xh - (((s:ℝ):ℂ)*Complex.I) • Yh))
  rcases hs with rfl | rfl
  · rw [Recurrence.fourier_one_cos_sin]
    simp only [Int.cast_one,Complex.ofReal_one,one_mul]
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast
    match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · rw [Recurrence.fourier_neg_one_cos_sin]
    simp only [Int.cast_neg,Int.cast_one,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast
    match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem q32_signedAxis_intertwines (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) (j : ℤ) (a : PhaseL2 surface μ) :
    angularProjection surface μ (j+s) (q32SignedAxisOperator surface μ F δ s a) =
      q32SignedAxisOperator surface μ F δ s (angularProjection surface μ j a) := by
  let D := q32SignedAxisOperator surface μ F δ s
  unfold angularProjection
  change (∫ θ : Direction, fourier (-(j+s)) θ • angularPullback surface μ θ (D a) ∂angleHaar) =
    D (∫ θ : Direction, fourier (-j) θ • angularPullback surface μ θ a ∂angleHaar)
  rw [← D.integral_comp_comm (angularProjection_integrable surface μ j a)]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    change fourier (-(j+s)) θ • angularPullback surface μ θ (q32SignedAxisOperator surface μ F δ s a) =
      D (fourier (-j) θ • angularPullback surface μ θ a)
    rw [q32_signed_axis_eigen surface μ F δ s hs θ a,map_smul,smul_smul,← fourier_add]
    rw [show -(j+s)+s = -j by omega]

private theorem q32_projection_sub (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (a b : PhaseL2 surface μ) :
    angularProjection surface μ j (a-b) = angularProjection surface μ j a - angularProjection surface μ j b := by
  unfold angularProjection
  simp_rw [map_sub,smul_sub]
  exact integral_sub (angularProjection_integrable surface μ j a)
    (angularProjection_integrable surface μ j b)

private theorem q32_projection_smul (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (j : ℤ) (c : ℂ) (a : PhaseL2 surface μ) :
    angularProjection surface μ j (c • a) = c • angularProjection surface μ j a := by
  unfold angularProjection
  simp_rw [map_smul,smul_comm (fourier (-j) _) c,integral_smul]

/-- The one outstanding fixed-scale longitudinal graph calculation.
Its geometry is only the given safe smoothing cover. -/
def Q32LongitudinalSmoothingGraphLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (δ : ℝ) (a : PhaseL2 surface μ), 0 < δ → Q32SafeSmoothingCover surface μ δ a →
    HasDerivAt (fun t : ℝ => koopman surface μ F t (positionSmoothing surface μ F δ a))
      (q32AxisSmooth surface μ F δ 1 a) 0

theorem q32_modeKernelAgreement_of_longitudinal (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (h : Q32LongitudinalSmoothingGraphLeaf surface μ F) :
    Q32FixedScaleModeKernelAgreementLeaf surface μ F := by
  intro δ a Xh hδ hcover hx j
  have heq := hx.unique (h δ a hδ hcover)
  rw [heq]
  let x := q32AxisComplexOperator surface μ F δ 1
  let y := q32AxisComplexOperator surface μ F δ Complex.I
  have hpoly (j : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
      angularProjection surface μ (j+s) (q32SignedAxisOperator surface μ F δ s a) =
        (2:ℂ)⁻¹ • (angularProjection surface μ (j+s) (x a) -
          (((s:ℝ):ℂ)*Complex.I) • angularProjection surface μ (j+s) (y a)) := by
    change angularProjection surface μ (j+s) ((2:ℂ)⁻¹ • (x a - (((s:ℝ):ℂ)*Complex.I) • y a)) = _
    rw [q32_projection_smul,q32_projection_sub,q32_projection_smul]
  have ha := (hpoly j 1 (Or.inl rfl)).symm.trans
    (q32_signedAxis_intertwines surface μ F δ 1 (Or.inl rfl) j a)
  have hb := (hpoly j (-1) (Or.inr rfl)).symm.trans
    (q32_signedAxis_intertwines surface μ F δ (-1) (Or.inr rfl) j a)
  constructor
  · simpa only [q32ProjectedPlus,q32SignedAxisOperator,q32LongitudinalSmooth,q32TransverseSmooth,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,q32AxisComplexOperator_apply,
      Int.cast_one,Complex.ofReal_one,one_mul,x,y,q32AxisSmooth] using ha
  · simpa only [q32ProjectedMinus,q32SignedAxisOperator,q32LongitudinalSmooth,q32TransverseSmooth,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,q32AxisComplexOperator_apply,
      Int.cast_neg,Int.cast_one,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,neg_smul,
      sub_neg_eq_add,← sub_eq_add_neg,x,y,q32AxisSmooth] using hb

#print axioms q32_signedAxis_intertwines
#print axioms q32_modeKernelAgreement_of_longitudinal
end Q32.FlatSurface.FourierParallel
