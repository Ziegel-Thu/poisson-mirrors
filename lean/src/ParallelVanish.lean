import ParallelCoefficient
import ParallelNorm
import ParallelGeometry
import ParallelFourier

/-!
# Theorem 2.1 closing argument: parallel L² coefficients vanish

Parent-approved direct child A2 (C03). Uses the actual surface and its actual
local-product measures, not arbitrary Hilbert modes. No flow or L∞ input.
The frozen parent explicitly combines its actual coefficient L², global norm,
geometric vanishing, and actual Fourier uniqueness children. Pending child
proofs are exposed in their own source modules.
-/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- On the connected infinite-area regular surface, parallel L² coefficients
are zero; actual fiber Fourier completeness then gives f=0 a.e. -/
theorem parallel_l2_modes_vanish
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hf : MemLp f 2 μ.liouville)
    (hparallel : CoefficientsParallel surface.regularFlat f) :
    f =ᵐ[μ.liouville] 0 := by
  have hcoeffzero : ∀ (j : ℤ) (e : DirectionChart (RegularPart X sing)),
      chartCoeff surface.regularFlat f e j =ᵐ[
        (volume : Measure Plane).restrict e.val.target] 0 := by
    intro j
    obtain ⟨g, hgL2, hglocal, hgnorm⟩ :=
      parallel_coefficient_norm_representative surface μ f hf j
        (fun e => chartCoeff_memLp_two surface μ f hf e j) (hparallel j)
    have hgzero := surface_locallyConstant_L2_zero surface μ g hgL2 hglocal
    intro e
    filter_upwards [hgnorm e] with z hz
    exact norm_eq_zero.mp (hz.trans (hgzero (e.val.symm z)))
  apply chartPull_ae_zero_implies_bundle_ae_zero surface μ f hf
  intro e
  exact localFourier_zero_implies_product_zero _ _
    (chartPull_memLp_two surface μ f hf e) (fun j => hcoeffzero j e)

#check @parallel_l2_modes_vanish
#print axioms parallel_l2_modes_vanish

end Q32.FlatSurface
