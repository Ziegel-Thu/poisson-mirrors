import Q32FirstLimitTransverseFrontier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_shift_rotation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t β β' : ℝ) (γ : Direction) (hβ : (β' : Direction) = (β : Direction) + γ)
    (a : PhaseL2 surface μ) :
    angularPullback surface μ γ (positionShift surface μ F t β a) =
      positionShift surface μ F t β' (angularPullback surface μ γ a) := by
  letI : ProperSpace X := surface.proper
  let R := fiberRotate surface.regularFlat γ
  let U := positionShiftMap surface μ F t β
  let V := positionShiftMap surface μ F t β'
  have hR := fiberRotate_measurePreserving surface.regularFlat μ γ
  have hV := positionShiftMap_measurePreserving surface μ F t β'
  have hEQ (q : RegularPhase surface) : U (R q) = R (V q) := by
    dsimp [U,V,R,positionShiftMap]
    simp only [← fiberRotate_add,Real.Angle.coe_neg,hβ]
    congr 2 <;> abel
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (positionShift surface μ F t β a) hR,
    hR.quasiMeasurePreserving.ae_eq_comp (positionShift_coe_ae surface μ F t β a),
    positionShift_coe_ae surface μ F t β' (angularPullback surface μ γ a),
    hV.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving a hR)]
    with q h₁ h₂ h₃ h₄
  change angularPullback surface μ γ (positionShift surface μ F t β a) q =
    positionShift surface μ F t β a (R q) at h₁
  change positionShift surface μ F t β a (R q) = a (U (R q)) at h₂
  change angularPullback surface μ γ a (V q) = a (R (V q)) at h₄
  rw [h₁,h₂,h₃,h₄,hEQ]

theorem q32_kernel_rotation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (d : ℝ) (γ : Direction) (a : PhaseL2 surface μ)
    (k l : Plane → ℝ) (hk : Integrable k volume)
    (hkl : ∀ z : Plane, l (directionVector γ * z) = k z) :
    angularPullback surface μ γ (positionKernelAverage surface μ F k d a) =
      positionKernelAverage surface μ F l d (angularPullback surface μ γ a) := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation γ.toCircle
  let V := (angularPullback surface μ γ).toContinuousLinearMap.restrictScalars ℝ
  let A := angularPullback surface μ γ a
  unfold positionKernelAverage
  change V (∫ z : Plane, k z • positionShift surface μ F (d*‖z‖) z.arg a) =
      ∫ z : Plane, l z • positionShift surface μ F (d*‖z‖) z.arg A
  rw [← V.integral_comp_comm (positionKernel_integrable_orbit surface μ F k hk d a)]
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : Plane => l z • positionShift surface μ F (d*‖z‖) z.arg A)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change V (k z • positionShift surface μ F (d*‖z‖) z.arg a) =
      l (R z) • positionShift surface μ F (d*‖R z‖) (R z).arg A
    rw [V.map_smul,LinearIsometryEquiv.norm_map,show l (R z) = _ from hkl z]
    by_cases hz : z = 0
    · subst z
      simp [A,V]
    · have hvec : directionVector γ ≠ 0 := Circle.coe_ne_zero _
      have hargγ : (Complex.arg (directionVector γ) : Direction) = γ := by
        rw [directionVector,Real.Angle.coe_toCircle]
        exact Complex.arg_cos_add_sin_mul_I_coe_angle _
      have harg : (((R z).arg : ℝ) : Direction) = (z.arg : Direction) + γ := by
        change (Complex.arg (directionVector γ * z) : Direction) = _
        rw [Complex.arg_mul_coe_angle hvec hz,hargγ,add_comm]
      exact congrArg (k z • ·) (q32_shift_rotation surface μ F (d*‖z‖) z.arg (R z).arg γ harg a)

theorem q32_positionSmoothing_rotation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (d : ℝ) (γ : Direction) (a : PhaseL2 surface μ) :
    angularPullback surface μ γ (positionSmoothing surface μ F d a) =
      positionSmoothing surface μ F d (angularPullback surface μ γ a) := by
  apply q32_kernel_rotation surface μ F _ _ _ _ _ planeKernel_integrable
  intro z
  exact planeKernel_radial _ _ ((_root_.rotation γ.toCircle).norm_map z)

private theorem q32_kernel_deriv_rotation (γ : Direction) (v z : Plane) :
    positionDerivativeWeight (directionVector γ * v) (directionVector γ * z) =
      positionDerivativeWeight v z := by
  let R : Plane ≃ₗᵢ[ℝ] Plane := _root_.rotation γ.toCircle
  have hR : ∀ z, R z = directionVector γ * z := fun _ => rfl
  have heq : planeKernel ∘ R = planeKernel := by
    funext p
    exact planeKernel_radial _ _ (R.norm_map p)
  have D := ((planeKernel_smooth.differentiable (by simp) (R z)).hasFDerivAt).comp z
    R.toContinuousLinearEquiv.hasFDerivAt
  change HasFDerivAt (planeKernel ∘ R) _ z at D
  rw [heq] at D
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L v) D.fderiv
  exact h.symm

def q32AxisSmooth (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (v : Plane) (a : PhaseL2 surface μ) : PhaseL2 surface μ :=
  δ⁻¹ • positionKernelAverage surface μ F (positionDerivativeWeight v) (-δ) a

theorem q32_axisSmooth_rotation (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℝ) (γ : Direction) (v : Plane) (a : PhaseL2 surface μ) :
    angularPullback surface μ γ (q32AxisSmooth surface μ F δ v a) =
      q32AxisSmooth surface μ F δ (directionVector γ * v) (angularPullback surface μ γ a) := by
  let R := (angularPullback surface μ γ).toContinuousLinearMap.restrictScalars ℝ
  unfold q32AxisSmooth
  change R (δ⁻¹ • _) = _
  rw [map_smul]
  exact congrArg (δ⁻¹ • ·) (q32_kernel_rotation surface μ F (-δ) γ a
    (positionDerivativeWeight v) (positionDerivativeWeight (directionVector γ * v))
    (positionDerivativeWeight_integrable v) (q32_kernel_deriv_rotation γ v))

#print axioms q32_shift_rotation
#print axioms q32_kernel_rotation
#print axioms q32_positionSmoothing_rotation
#print axioms q32_axisSmooth_rotation
end Q32.FlatSurface.FourierParallel
