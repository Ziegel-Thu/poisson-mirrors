import Q32ScaleCoreEmpty

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

def q32ProjectedPlus (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (Xh Yh : PhaseL2 surface μ) (j : ℤ) :=
  (2 : ℂ)⁻¹ • (angularProjection surface μ (j+1) Xh -
    Complex.I • angularProjection surface μ (j+1) Yh)

def q32ProjectedMinus (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (Xh Yh : PhaseL2 surface μ) (j : ℤ) :=
  (2 : ℂ)⁻¹ • (angularProjection surface μ (j-1) Xh +
    Complex.I • angularProjection surface μ (j-1) Yh)

theorem q32_projectedModes_sum (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (Xh Yh : PhaseL2 surface μ) (j : ℤ) :
    angularProjection surface μ (j+1) Xh =
      q32ProjectedPlus surface μ Xh Yh j + q32ProjectedMinus surface μ Xh Yh (j+2) := by
  unfold q32ProjectedPlus q32ProjectedMinus
  rw [show j+2-1 = j+1 by omega,← smul_add]
  let a := angularProjection surface μ (j+1) Xh
  let b := Complex.I • angularProjection surface μ (j+1) Yh
  change a = (2:ℂ)⁻¹ • (a-b+(a+b))
  rw [show a-b+(a+b) = (2:ℂ) • a by rw [two_smul]; abel,
    smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem q32_projectedModes_transverse (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (Xh Yh : PhaseL2 surface μ) (j : ℤ) :
    angularProjection surface μ (j+1) Yh = Complex.I •
      (q32ProjectedPlus surface μ Xh Yh j - q32ProjectedMinus surface μ Xh Yh (j+2)) := by
  unfold q32ProjectedPlus q32ProjectedMinus
  rw [show j+2-1 = j+1 by omega,← smul_sub]
  let a := angularProjection surface μ (j+1) Xh
  let b := angularProjection surface μ (j+1) Yh
  change b = Complex.I • ((2:ℂ)⁻¹ • (a-Complex.I • b-(a+Complex.I • b)))
  rw [show a-Complex.I • b-(a+Complex.I • b) = -((2:ℂ) • (Complex.I • b)) by rw [two_smul]; abel,
    smul_neg,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
    one_smul,smul_neg,smul_smul,Complex.I_mul_I,neg_smul,one_smul,neg_neg]

def Q32FixedScaleWeakCoefficientLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (δ : ℝ) (a Xh : PhaseL2 surface μ), 0 < δ →
    Q32SafeSmoothingCover surface μ δ a →
    HasDerivAt (fun t : ℝ => koopman surface μ F t (positionSmoothing surface μ F δ a)) Xh 0 →
    HasFourierWeakDerivatives surface μ (positionSmoothing surface μ F δ a)
      (q32ProjectedPlus surface μ Xh (q32TransverseSmooth surface μ F δ a))
      (q32ProjectedMinus surface μ Xh (q32TransverseSmooth surface μ F δ a))

def Q32FixedScaleStokesLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ) : Prop :=
  ∀ (δ : ℝ) (a Xh : PhaseL2 surface μ), 0 < δ →
    Q32SafeSmoothingCover surface μ δ a →
    HasDerivAt (fun t : ℝ => koopman surface μ F t (positionSmoothing surface μ F δ a)) Xh 0 →
    ∀ j, ‖q32ProjectedPlus surface μ Xh (q32TransverseSmooth surface μ F δ a) j‖ =
      ‖q32ProjectedMinus surface μ Xh (q32TransverseSmooth surface μ F δ a) j‖

theorem q32_fixedScaleModal_of_two_leaves (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hweak : Q32FixedScaleWeakCoefficientLeaf surface μ F)
    (hStokes : Q32FixedScaleStokesLeaf surface μ F) : Q32FixedScaleModalLeaf surface μ F := by
  intro δ a Xh hδ hcover hx
  let Yh := q32TransverseSmooth surface μ F δ a
  exact ⟨q32ProjectedPlus surface μ Xh Yh,q32ProjectedMinus surface μ Xh Yh,
    hweak δ a Xh hδ hcover hx, hStokes δ a Xh hδ hcover hx,
    q32_projectedModes_sum surface μ Xh Yh,q32_projectedModes_transverse surface μ Xh Yh⟩

#print axioms q32_projectedModes_sum
#print axioms q32_projectedModes_transverse
#print axioms q32_fixedScaleModal_of_two_leaves
end Q32.FlatSurface.FourierParallel
