import Q32ModeIntertwining

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_directionVector_add (α β : Direction) :
    directionVector (α+β) = directionVector α * directionVector β := by
  simp only [directionVector,Real.Angle.toCircle_add,Circle.coe_mul]

private theorem q32_right_angle_Vector : directionVector ((Real.pi / 2 : ℝ) : Direction) = Complex.I := by
  simp [directionVector,Real.Angle.coe_toCircle]

private theorem q32_neg_right_angle_Vector : directionVector ((-Real.pi / 2 : ℝ) : Direction) = -Complex.I := by
  simp [directionVector,Real.Angle.coe_toCircle,neg_div]

private theorem q32_rotate_chartPull_ae (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (e : DirectionChart (RegularPart X sing))
    (γ : Direction) (a : PhaseL2 surface μ) :
    chartPull surface.regularFlat (angularPullback surface μ γ a) e =ᵐ[
        ((volume : Measure Plane).restrict e.val.target).prod angleHaar]
      fun w => chartPull surface.regularFlat a e (w.1,w.2+γ) := by
  letI : ProperSpace X := surface.proper
  have h := q32_chartPull_ae_congr surface μ e
    (Lp.coeFn_compMeasurePreserving a (fiberRotate_measurePreserving surface.regularFlat μ γ))
  filter_upwards [h] with w hw
  change chartPull surface.regularFlat (angularPullback surface μ γ a) e w = _ at hw
  rw [hw]
  by_cases ht : w.1 ∈ e.val.target
  · simp only [chartPull,dif_pos ht,Function.comp_apply,fiberRotate_mk]
  · simp only [chartPull,dif_neg ht]

theorem q32_transverse_transport_from_rotated (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (w Yh : PhaseL2 surface μ)
    (hx : HasLocalTransport surface
      (angularPullback surface μ ((-Real.pi/2:ℝ):Direction) w)
      (angularPullback surface μ ((-Real.pi/2:ℝ):Direction) Yh)) :
    HasLocalTransverseTransport surface w Yh := by
  intro e φ hφ hc hs ψ hψ
  let γ : Direction := ((-Real.pi/2:ℝ):Direction)
  let ν := ((volume : Measure Plane).restrict e.val.target).prod angleHaar
  let R : Plane × Direction ≃ᵐ Plane × Direction :=
    (MeasurableEquiv.refl Plane).prodCongr ((Homeomorph.addRight (-γ)).toMeasurableEquiv)
  have hγ : MeasurePreserving (fun θ : Direction => θ + -γ) angleHaar angleHaar := by
    change MeasurePreserving (fun θ : AddCircle (2*Real.pi) => θ + (show AddCircle (2*Real.pi) from -γ))
      AddCircle.haarAddCircle AddCircle.haarAddCircle
    exact measurePreserving_add_right _ _
  have hR : MeasurePreserving R ν ν := (MeasurePreserving.id _).prod hγ
  let ψ' (θ : Direction) := ψ (θ+γ)
  have hψ' : Continuous ψ' := hψ.comp (continuous_id.add continuous_const)
  let A (p : Plane × Direction) :=
    ((fderiv ℝ φ p.1) (directionVector p.2)) •
      (ψ' p.2 * chartPull surface.regularFlat w e (p.1,p.2+γ))
  let B (p : Plane × Direction) :=
    φ p.1 • (ψ' p.2 * chartPull surface.regularFlat Yh e (p.1,p.2+γ))
  have ha : (∫ p,A p ∂ν) = -(∫ p,B p ∂ν) := by
    have h := hx e φ hφ hc hs ψ' hψ'
    have hw := q32_rotate_chartPull_ae surface μ e γ w
    have hY := q32_rotate_chartPull_ae surface μ e γ Yh
    have hl : (∫ p,A p ∂ν) = ∫ p : Plane × Direction,
        ((fderiv ℝ φ p.1) (directionVector p.2)) •
          (ψ' p.2 * chartPull surface.regularFlat (angularPullback surface μ γ w) e p) ∂ν :=
      integral_congr_ae (hw.symm.mono fun p hp => by dsimp [A] at *; rw [hp])
    have hr : (∫ p,B p ∂ν) = ∫ p : Plane × Direction, φ p.1 •
        (ψ' p.2 * chartPull surface.regularFlat (angularPullback surface μ γ Yh) e p) ∂ν :=
      integral_congr_ae (hY.symm.mono fun p hp => by dsimp [B] at *; rw [hp])
    rw [hl,hr]
    exact h
  have hv : directionVector (-γ) = Complex.I := by
    rw [show -γ = ((Real.pi/2:ℝ):Direction) by simp [γ,neg_div]]
    exact q32_right_angle_Vector
  have hleft (p : Plane × Direction) : A (R p) =
      ((fderiv ℝ φ p.1) (directionVector p.2 * Complex.I)) •
          (ψ p.2 * chartPull surface.regularFlat w e p) := by
    rcases p with ⟨x,θ⟩
    change ((fderiv ℝ φ x) (directionVector (θ + -γ))) •
      (ψ (θ + -γ + γ) * chartPull surface.regularFlat w e (x,θ + -γ + γ)) = _
    rw [q32_directionVector_add,hv,neg_add_cancel_right]
  have hright (p : Plane × Direction) : B (R p) =
      φ p.1 • (ψ p.2 * chartPull surface.regularFlat Yh e p) := by
    rcases p with ⟨x,θ⟩
    change φ x • (ψ (θ + -γ + γ) * chartPull surface.regularFlat Yh e (x,θ + -γ + γ)) = _
    rw [neg_add_cancel_right]
  rw [← hR.integral_comp' A,← hR.integral_comp' B] at ha
  simpa only [hleft,hright] using ha

private theorem q32_angularPullback_safe_cover (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (δ : ℝ) (a : PhaseL2 surface μ) (γ : Direction)
    (ha : Q32SafeSmoothingCover surface μ δ a) :
    Q32SafeSmoothingCover surface μ δ (angularPullback surface μ γ a) := by
  letI : ProperSpace X := surface.proper
  obtain ⟨R,hR,h,s⟩ := ha
  refine ⟨R,hR,?_,s⟩
  let hp := fiberRotate_measurePreserving surface.regularFlat μ γ
  filter_upwards [Lp.coeFn_compMeasurePreserving a hp,hp.quasiMeasurePreserving.tendsto_ae h] with q hq hz hn
  change angularPullback surface μ γ a q = a (fiberRotate surface.regularFlat γ q) at hq
  exact hq.trans (hz (by simpa [phaseProj] using hn))

theorem q32_fixedScaleTransverse_of_longitudinal (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (h : Q32LongitudinalSmoothingGraphLeaf surface μ F) : Q32FixedScaleTransverseLeaf surface μ F := by
  intro δ a hδ ha
  let γ : Direction := ((-Real.pi/2:ℝ):Direction)
  let A := angularPullback surface μ γ a
  have hD := h δ A hδ (q32_angularPullback_safe_cover surface μ δ a γ ha)
  have hS := q32_positionSmoothing_rotation surface μ F δ γ a
  have hK := q32_axisSmooth_rotation surface μ F δ γ Complex.I a
  rw [show directionVector γ * Complex.I = 1 by
    change directionVector ((-Real.pi/2:ℝ):Direction) * Complex.I = _
    rw [q32_neg_right_angle_Vector,neg_mul,Complex.I_mul_I,neg_neg]] at hK
  rw [← hS,← hK] at hD
  exact q32_transverse_transport_from_rotated surface μ _ _
    (strongDerivative_hasLocalTransport surface μ F _ _ hD)

#print axioms q32_transverse_transport_from_rotated
#print axioms q32_fixedScaleTransverse_of_longitudinal
end Q32.FlatSurface.FourierParallel
