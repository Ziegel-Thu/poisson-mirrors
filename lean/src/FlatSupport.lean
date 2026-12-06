import FlatSurfaceDefs
import FlatSupportMeasure
import FlatSupportGeometry

/-!
# Bounded functions with compact COMPLETED-base support belong to L²

Parent-approved direct child AK (C03). Compact sets may include cone points.
Finite area above such a compact completed-base set must be proved from the
local Euclidean/cone geometry and genuine measure formulas, not assumed as a field.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Q32.FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- §2.1 p.3: the actual Liouville mass above any compact set in the
COMPLETED surface is finite.  The compact set may contain cone points.
The geometric proof is supplied by the actual flat/cone area lemmas. -/
theorem liouville_compact_base_lt_top
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (K : Set X) (hK : IsCompact K) :
    μ.liouville ((phaseProj surface) ⁻¹' K) < ⊤ := by
  rw [surfaceLiouville_base_mass surface μ K hK.isClosed.measurableSet]
  exact surfaceArea_compact_lt_top surface μ K hK

/-- §2.1 p.3. Genuine assembly of the geometric finite-mass child and the
measure-theoretic finite-carrier child.  The original AK signature is unchanged. -/
theorem bounded_baseCompact_memLp_two
    (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat)
    (f : DirectionBundle surface.regularFlat → ℂ)
    (hbdd : MemLp f ∞ μ.liouville)
    (hK : BaseCompactSupport μ.liouville (phaseProj surface) f) :
    MemLp f 2 μ.liouville := by
  letI : ProperSpace X := surface.proper
  obtain ⟨K, hcompact, hzero⟩ := hK
  have hproj : Measurable (phaseProj surface) :=
    measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat)
  exact memLp_two_of_memLp_top_ae_zero_off hbdd
    (hcompact.isClosed.measurableSet.preimage hproj)
    (liouville_compact_base_lt_top surface μ K hcompact) hzero

#check @liouville_compact_base_lt_top
#print axioms liouville_compact_base_lt_top
#check @bounded_baseCompact_memLp_two
#print axioms bounded_baseCompact_memLp_two

end Q32.FlatSurface
