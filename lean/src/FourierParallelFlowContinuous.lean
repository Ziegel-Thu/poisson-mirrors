import Mathlib.Topology.Algebra.Group.Quotient
import FlatSupport
import MeasurableLpFlowContinuity

noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem regularPhase_secondCountable (surface : EuclideanConeSurface X sing) :
    SecondCountableTopology (RegularPhase surface) := by
  letI : ProperSpace X := surface.proper
  letI : SecondCountableTopology Real.Angle := by
    unfold Real.Angle AddCircle
    exact QuotientAddGroup.instSecondCountableTopology (AddSubgroup.zmultiples (2 * Real.pi))
  obtain ⟨D, hD, _, hcover⟩ := direction_countable_chart_cover surface.regularFlat
  letI : Countable D := hD.to_subtype
  let U (e : D) : Set (RegularPhase surface) :=
    {q | directionProj surface.regularFlat q ∈ e.val.val.source}
  letI (e : D) : SecondCountableTopology (U e) :=
    (directionLocalHomeomorph surface.regularFlat e.val).isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
    (fun e => isOpen_directionProj_source surface.regularFlat e.val)
  simpa only [U, iUnion_subtype] using hcover

theorem regularPhase_sigmaFinite (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : SigmaFinite μ.liouville := by
  letI : ProperSpace X := surface.proper
  let S (n : ℕ) := phaseProj surface ⁻¹' compactCovering X n
  refine Measure.sigmaFinite_of_countable (countable_range S) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact liouville_compact_base_lt_top surface μ _ (isCompact_compactCovering X n)
  · change ⋃₀ range S = univ
    rw [sUnion_range]
    change (⋃ n, phaseProj surface ⁻¹' compactCovering X n) = univ
    rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]

/-- Strong continuity of the actual Q32 Koopman action, derived from the
jointly measurable flow law, genuine chart topology and area. -/
theorem regularFlow_Lp_pullback_continuous (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a : Lp ℂ 2 μ.liouville) :
    Continuous (fun t : ℝ => Lp.compMeasurePreserving (F.map t) (F.preserving t) a) := by
  letI := regularPhase_secondCountable surface
  letI := regularPhase_sigmaFinite surface μ
  exact continuous_lp_pullback_real_action μ.liouville F.map F.preserving
    F.measurable F.zero F.add a

#print axioms regularFlow_Lp_pullback_continuous
end Q32.FlatSurface.FourierParallel
