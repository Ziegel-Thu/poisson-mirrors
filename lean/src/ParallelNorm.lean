import FlatSurfaceDefs
import ParallelNormGlue
import ParallelWeakLocal
import ParallelNormL2

/-! The actual weakly parallel coefficient has a real global norm
representative.  Only the norm is global; this does not trivialize the
complex line bundle or assume any total gradient summability. -/

noncomputable section
open Set MeasureTheory

namespace Q32.FlatSurface

/-- On the actual open chart interior, two weak zero derivatives give a
locally constant representative. No weak derivative of a boundary zero
extension is assumed. -/
theorem plane_weaklyParallel_locallyConstant_representative
    (U : Set Plane) (hU : IsOpen U) (F : Plane → ℂ)
    (hF : MemLp F 2 ((volume : Measure Plane).restrict U))
    (hparallel : WeaklyParallelOn U F) :
    ∃ a : Plane → ℂ, F =ᵐ[(volume : Measure Plane).restrict U] a ∧
      ∀ x ∈ U, ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, a y = a x := by
  exact ParallelWeakLocal.plane_weaklyParallel_locallyConstant_representative U hU F hF hparallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Actual Fourier coefficient covariance on chart overlaps makes the local
constant representatives' norms agree, and glues a real locally constant norm. -/
theorem chartCoefficient_norm_glue
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville) (j : ℤ)
    (a : DirectionChart (RegularPart X sing) → Plane → ℂ)
    (hae : ∀ e, chartCoeff surface.regularFlat f e j =ᵐ[
      (volume : Measure Plane).restrict e.val.target] a e)
    (hloc : ∀ e, ∀ x ∈ e.val.target, ∃ V : Set Plane,
      IsOpen V ∧ x ∈ V ∧ V ⊆ e.val.target ∧ ∀ y ∈ V, a e y = a e x) :
    ∃ g : RegularPart X sing → ℝ, IsLocallyConstant g ∧
      ∀ e : DirectionChart (RegularPart X sing),
        (fun z => ‖chartCoeff surface.regularFlat f e j z‖) =ᵐ[
          (volume : Measure Plane).restrict e.val.target]
          (fun z => g (e.val.symm z)) := by
  letI : ProperSpace X := surface.proper
  exact ParallelNormGlue.norm_glue surface.regularFlat μ f j a hae hloc

/-- The actual coefficient bound, actual chart measures, and original global
L² input bound the genuine global norm. Local L² bounds are not summed over
overlapping charts. -/
theorem chartCoefficient_norm_memLp
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville) (j : ℤ)
    (g : RegularPart X sing → ℝ) (hg : Continuous g)
    (hnorm : ∀ e : DirectionChart (RegularPart X sing),
      (fun z => ‖chartCoeff surface.regularFlat f e j z‖) =ᵐ[
        (volume : Measure Plane).restrict e.val.target]
        (fun z => g (e.val.symm z))) :
    MemLp g 2 μ.area := by
  exact ParallelNormL2.norm_memLp surface μ f hf j g hg hnorm

/-- Weak zero derivatives yield local constant representatives; the actual
unit-modulus chart cocycle glues their norms and the original L² function
controls the global norm's L² integral. -/
theorem parallel_coefficient_norm_representative
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ) (hf : MemLp f 2 μ.liouville)
    (j : ℤ)
    (hL2 : ∀ e : DirectionChart (RegularPart X sing),
      MemLp (chartCoeff surface.regularFlat f e j) 2
        ((volume : Measure Plane).restrict e.val.target))
    (hparallel : ∀ e : DirectionChart (RegularPart X sing),
      WeaklyParallelOn e.val.target (chartCoeff surface.regularFlat f e j)) :
    ∃ g : RegularPart X sing → ℝ,
      MemLp g 2 μ.area ∧ IsLocallyConstant g ∧
      ∀ e : DirectionChart (RegularPart X sing),
        (fun z => ‖chartCoeff surface.regularFlat f e j z‖) =ᵐ[
          (volume : Measure Plane).restrict e.val.target]
          (fun z => g (e.val.symm z)) := by
  classical
  have hlocal : ∀ e : DirectionChart (RegularPart X sing),
      ∃ a : Plane → ℂ,
        chartCoeff surface.regularFlat f e j =ᵐ[
          (volume : Measure Plane).restrict e.val.target] a ∧
        ∀ x ∈ e.val.target, ∃ V : Set Plane,
          IsOpen V ∧ x ∈ V ∧ V ⊆ e.val.target ∧ ∀ y ∈ V, a y = a x := by
    intro e
    exact plane_weaklyParallel_locallyConstant_representative e.val.target e.val.open_target
      (chartCoeff surface.regularFlat f e j) (hL2 e) (hparallel e)
  choose a hae hloc using hlocal
  obtain ⟨g, hgloc, hgnorm⟩ := chartCoefficient_norm_glue surface μ f hf j a hae hloc
  exact ⟨g, chartCoefficient_norm_memLp surface μ f hf j g hgloc.continuous hgnorm,
    hgloc, hgnorm⟩

#print axioms plane_weaklyParallel_locallyConstant_representative
#print axioms chartCoefficient_norm_glue
#print axioms chartCoefficient_norm_memLp
#print axioms parallel_coefficient_norm_representative
end Q32.FlatSurface
