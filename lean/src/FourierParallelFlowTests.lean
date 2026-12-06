import ChartStrongVerified

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- A compact chart test lies in the actual strong generator domain, with
the derivative supplied by `local_straight`. This is the explicitly named
chart/domain bridge still to prove, not an extra premise of the public A1. -/
theorem flowChartTest_has_strong_derivative
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.val.target)
    (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    ∃ ht : MemLp (flowChartTest surface e φ ψ) 2 μ.liouville,
    ∃ hd : MemLp (flowChartDerivative surface e φ ψ) 2 μ.liouville,
      HasDerivAt (fun t : ℝ => koopman surface μ F t
          (ht.toLp (flowChartTest surface e φ ψ)))
        (hd.toLp (flowChartDerivative surface e φ ψ)) 0 := by
  exact flowChartTest_has_strong_derivative_verified surface μ F e φ hφ hc hs ψ hψ

#print axioms flowChartTest_has_strong_derivative

/-- The true L² pairing of the lifted chart derivative is the local product
integral in `HasLocalTransport`, by the specified Liouville chart formula. -/
theorem flowChartDerivative_pairing_eq_integral
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ) (ψ : Direction → ℂ)
    (hd : MemLp (flowChartDerivative surface e φ ψ) 2 μ.liouville) :
    firstLinearPairing surface μ (hf.toLp f)
      (hd.toLp (flowChartDerivative surface e φ ψ)) =
      ∫ w : Plane × Direction,
        ((fderiv ℝ φ w.1) (directionVector w.2)) •
          (ψ w.2 * chartPull surface.regularFlat f e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  letI : ProperSpace X := surface.proper
  let Q : DirectionBundle surface.regularFlat → ℂ :=
    fun q => star (flowChartDerivative surface e φ ψ q) * f q
  let I : Plane × Direction → ℂ := fun w =>
    ((fderiv ℝ φ w.1) (directionVector w.2)) •
      (ψ w.2 * chartPull surface.regularFlat f e w)
  have hpair : firstLinearPairing surface μ (hf.toLp f)
      (hd.toLp (flowChartDerivative surface e φ ψ)) = ∫ q, Q q ∂μ.liouville := by
    rw [firstLinearPairing, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hd.coeFn_toLp] with q hqf hqd
    rw [RCLike.inner_apply', hqf, hqd]
    rfl
  have hoff : ∀ q ∉ {q : DirectionBundle surface.regularFlat |
      directionProj surface.regularFlat q ∈ e.val.source}, Q q = 0 := by
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp [Q, flowChartDerivative, liftChartExpression, hq]
  have hpoint (w : e.val.source × Direction) :
      Q (directionChartMap surface.regularFlat e w) = I (parallelChartProductMap e w) := by
    have hD : flowChartDerivative surface e φ ψ
        (directionChartMap surface.regularFlat e w) =
        star (((fderiv ℝ φ (e.val w.1)) (directionVector w.2)) • ψ w.2) := by
      simp [flowChartDerivative, liftChartExpression, directionChartMap, w.1.property,
        directionLocalEquiv_mk]
    dsimp only [Q, I]
    rw [hD, star_star, chartPull_parallelChartProductMap]
    change (((fderiv ℝ φ (e.val w.1)) (directionVector w.2)) • ψ w.2) *
        f (directionChartMap surface.regularFlat e w) =
      ((fderiv ℝ φ (e.val w.1)) (directionVector w.2)) •
        (ψ w.2 * f (directionChartMap surface.regularFlat e w))
    exact smul_mul_assoc _ _ _
  calc
    _ = ∫ q, Q q ∂μ.liouville := hpair
    _ = ∫ q in {q : DirectionBundle surface.regularFlat |
        directionProj surface.regularFlat q ∈ e.val.source}, Q q ∂μ.liouville :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
    _ = ∫ w : e.val.source × Direction, Q (directionChartMap surface.regularFlat e w)
        ∂((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod angleHaar) := by
      rw [μ.liouville_chart e]
      exact (parallelDirectionChartMap_measurableEmbedding surface.regularFlat e).integral_map Q
    _ = ∫ w : e.val.source × Direction, I (parallelChartProductMap e w)
        ∂((μ.area.comap (Subtype.val : e.val.source → RegularPart X sing)).prod angleHaar) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = _ := (parallelChartProductMap_measurePreserving surface.regularFlat μ e).integral_comp
      (parallelChartProductMap_measurableEmbedding e) I

#print axioms flowChartDerivative_pairing_eq_integral

end Q32.FlatSurface.FourierParallel
