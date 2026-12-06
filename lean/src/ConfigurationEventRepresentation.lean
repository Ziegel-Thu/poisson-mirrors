import ConfigurationEventReconstruction
import ConfigurationEventFiniteAtomic

/-! Exact cellwise finite-atomic criterion for the range of the actual Raw counting map.
The measurable finite-atomic range and the Raw reconstruction are separate obligations. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace Q32.ConfigurationEventRepresentation
open PoissonModel

theorem measurableSet_finiteCell (z : Grid) :
    MeasurableSet {η : Config | FiniteCell η z} := by
  exact ConfigurationEventFiniteAtomic.measurableSet_finiteAtomic.preimage
    (ConfigurationEventFiniteMeasures.measurable_restrict (markedCell z)
      (measurableSet_markedCell z))

theorem measurableSet_representable :
    MeasurableSet {η : Config | ∃ ω : Raw, counting ω = η} := by
  have heq : {η : Config | ∃ ω : Raw, counting ω = η} =
      ⋂ z : Grid, {η : Config | FiniteCell η z} := by
    ext η
    simp only [mem_setOf_eq, mem_iInter, representable_iff_finiteCell]
  rw [heq]
  exact MeasurableSet.iInter measurableSet_finiteCell

#print axioms Q32.ConfigurationEventRepresentation.measurableSet_representable
end Q32.ConfigurationEventRepresentation
