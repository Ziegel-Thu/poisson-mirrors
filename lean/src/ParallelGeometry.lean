import ParallelArea
import ParallelRegularConnected

/-! The precise geometric inputs to the final parallel-section argument.
Regular connectedness and infinite actual area must follow from the existing
cone and nonempty planar-end data, rather than being added as surface fields. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

/-- A genuine real L² constant on an infinite measure space is zero. -/
theorem real_constant_memLp_two_zero {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (hν : ν Set.univ = ⊤) (c : ℝ)
    (hc : MemLp (fun _ : α => c) 2 ν) : c = 0 := by
  rcases (memLp_const_iff (by norm_num) (by norm_num)).mp hc with hc0 | hfin
  · exact hc0
  · rw [hν] at hfin
    exact (lt_irrefl _ hfin).elim

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Removing the finitely many genuine cone vertices preserves connectedness. -/
theorem regularPart_connectedSpace (surface : EuclideanConeSurface X sing) :
    ConnectedSpace (RegularPart X sing) := by
  exact ParallelConnectivity.regular_connected surface

/-- At least one actual Euclidean planar end forces infinite actual area. -/
theorem surfaceArea_infinite
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat) :
    μ.area Set.univ = ⊤ := by
  exact ParallelArea.surface_area_infinite surface μ

/-- The genuine connected/infinite-area geometry annihilates any locally
constant real L² representative. -/
theorem surface_locallyConstant_L2_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (g : RegularPart X sing → ℝ) (hg : MemLp g 2 μ.area)
    (hloc : IsLocallyConstant g) : ∀ x, g x = 0 := by
  letI : ConnectedSpace (RegularPart X sing) := regularPart_connectedSpace surface
  intro x
  have hconst := hloc.eq_const x
  rw [hconst] at hg
  exact real_constant_memLp_two_zero μ.area (surfaceArea_infinite surface μ) (g x) hg

#print axioms real_constant_memLp_two_zero
#print axioms regularPart_connectedSpace
#print axioms surfaceArea_infinite
#print axioms surface_locallyConstant_L2_zero
end Q32.FlatSurface
