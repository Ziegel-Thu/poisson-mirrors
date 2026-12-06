import Q32AuxDiskDerivative

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The actual position-kernel operator is bounded linear for any
integrable real kernel, including the signed derivative weight. -/
def positionKernelOperator (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (δ : ℝ) :
    PhaseL2 surface μ →L[ℝ] PhaseL2 surface μ := by
  let L : PhaseL2 surface μ →ₗ[ℝ] PhaseL2 surface μ := {
    toFun := positionKernelAverage surface μ F k δ
    map_add' := fun a b => by
      unfold positionKernelAverage
      simp only [map_add, smul_add]
      exact integral_add (positionKernel_integrable_orbit surface μ F k hk δ a)
        (positionKernel_integrable_orbit surface μ F k hk δ b)
    map_smul' := fun t a => by
      unfold positionKernelAverage
      have hpoint (z : Plane) :
          positionShift surface μ F (δ * ‖z‖) z.arg (t • a) =
            t • positionShift surface μ F (δ * ‖z‖) z.arg a :=
        ((positionShift surface μ F (δ * ‖z‖) z.arg).toLinearMap.restrictScalars ℝ).map_smul t a
      simp_rw [hpoint, smul_comm (k _) t, integral_smul, RingHom.id_apply] }
  exact L.mkContinuous (∫ z : Plane, |k z|)
    (positionKernelAverage_norm_le surface μ F k hk δ)

@[simp] theorem positionKernelOperator_apply (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (δ : ℝ) (a : PhaseL2 surface μ) :
    positionKernelOperator surface μ F k hk δ a = positionKernelAverage surface μ F k δ a := rfl

/-- Strong differentiation follows from local commutation in time,
with the same fixed scale on both sides of the difference quotient. -/
theorem positionKernelAverage_hasDerivAt_of_eventual_commutation
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (δ : ℝ) (a b : PhaseL2 surface μ)
    (h : HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ),
      koopman surface μ F t (positionKernelAverage surface μ F k δ a) =
        positionKernelAverage surface μ F k δ (koopman surface μ F t a)) :
    HasDerivAt (fun t : ℝ => koopman surface μ F t (positionKernelAverage surface μ F k δ a))
      (positionKernelAverage surface μ F k δ b) 0 := by
  let K := positionKernelOperator surface μ F k hk δ
  have hd := K.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  exact hd.congr_of_eventuallyEq hc

#print axioms positionKernelOperator
#print axioms positionKernelAverage_hasDerivAt_of_eventual_commutation
end Q32.FlatSurface.FourierParallel
