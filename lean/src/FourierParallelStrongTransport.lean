import FourierParallelGoodAverage
import FourierParallelFlowTests

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The true L² pairing of the lifted chart test is the local product
integral in `HasLocalTransport`, by the specified Liouville chart formula. -/
theorem flowChartTest_pairing_eq_integral
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (e : DirectionChart (RegularPart X sing)) (φ : Plane → ℝ) (ψ : Direction → ℂ)
    (hd : MemLp (flowChartTest surface e φ ψ) 2 μ.liouville) :
    firstLinearPairing surface μ (hf.toLp f)
      (hd.toLp (flowChartTest surface e φ ψ)) =
      ∫ w : Plane × Direction,
        φ w.1 •
          (ψ w.2 * chartPull surface.regularFlat f e w)
        ∂(((volume : Measure Plane).restrict e.val.target).prod angleHaar) := by
  letI : ProperSpace X := surface.proper
  let Q : DirectionBundle surface.regularFlat → ℂ :=
    fun q => star (flowChartTest surface e φ ψ q) * f q
  let I : Plane × Direction → ℂ := fun w =>
    φ w.1 •
      (ψ w.2 * chartPull surface.regularFlat f e w)
  have hpair : firstLinearPairing surface μ (hf.toLp f)
      (hd.toLp (flowChartTest surface e φ ψ)) = ∫ q, Q q ∂μ.liouville := by
    rw [firstLinearPairing, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hd.coeFn_toLp] with q hqf hqd
    rw [RCLike.inner_apply', hqf, hqd]
    rfl
  have hoff : ∀ q ∉ {q : DirectionBundle surface.regularFlat |
      directionProj surface.regularFlat q ∈ e.val.source}, Q q = 0 := by
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp [Q, flowChartTest, liftChartExpression, hq]
  have hpoint (w : e.val.source × Direction) :
      Q (directionChartMap surface.regularFlat e w) = I (parallelChartProductMap e w) := by
    have hD : flowChartTest surface e φ ψ
        (directionChartMap surface.regularFlat e w) =
        star ((φ (e.val w.1)) • ψ w.2) := by
      simp [flowChartTest, liftChartExpression, directionChartMap, w.1.property,
        directionLocalEquiv_mk]
    dsimp only [Q, I]
    rw [hD, star_star, chartPull_parallelChartProductMap]
    change ((φ (e.val w.1)) • ψ w.2) *
        f (directionChartMap surface.regularFlat e w) =
      (φ (e.val w.1)) •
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

/-- A true strong derivative of the actual flow is the local distributional
transport derivative, not just in the invariant (zero derivative) case. -/
theorem strongDerivative_hasLocalTransport
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (f b : PhaseL2 surface μ)
    (h : HasDerivAt (fun t : ℝ => koopman surface μ F t f) b 0) :
    HasLocalTransport surface f b := by
  intro e φ hφ hc hs ψ hψ
  obtain ⟨ht, hd, htest⟩ := flowChartTest_has_strong_derivative surface μ F e φ hφ hc hs ψ hψ
  have hk := firstLimit_generator_skew surface μ F f
    (ht.toLp (flowChartTest surface e φ ψ)) b
    (hd.toLp (flowChartDerivative surface e φ ψ)) h htest
  have hleft := flowChartTest_pairing_eq_integral surface μ b (Lp.memLp b) e φ ψ ht
  have hright := flowChartDerivative_pairing_eq_integral surface μ f (Lp.memLp f) e φ ψ hd
  rw [Lp.toLp_coeFn] at hleft hright
  rw [hleft, hright] at hk
  simpa only [neg_neg] using congrArg Neg.neg hk.symm

/-- In particular the genuine average already satisfies the weak endpoint
equation needed inside the spatial convolution, without choosing an a.e.
timewise derivative of the mask. -/
theorem timeAverage_hasLocalTransport
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (T : ℝ) (hT : 0 < T) (a : PhaseL2 surface μ) :
    HasLocalTransport surface (timeAverageL2 μ.liouville F.map F.preserving T a)
      ((T⁻¹ • (a - koopman surface μ F (-T) a)) : PhaseL2 surface μ) :=
  strongDerivative_hasLocalTransport surface μ F _ _
    (regularFlow_timeAverage_hasDerivAt surface μ F T hT a)

#print axioms strongDerivative_hasLocalTransport
#print axioms timeAverage_hasLocalTransport
end Q32.FlatSurface.FourierParallel
