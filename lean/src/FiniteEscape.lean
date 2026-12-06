import CompactRigidity
import Q32VerifiedFiniteMirror

/-!
# Paper §3: connect the actual compact-support rigidity theorem to finite mirrors

The geometry of the intrinsic completion and double remains an explicit
construction obligation.  Its output contains geometric, measure and trajectory
data only; it contains no escape, trapping-nullity or rigidity conclusion.
The finite-system theorem below actually calls the analytic rigidity theorem.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Classical

namespace Q32.Geometry
open FlatSurface

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The actual finite mirror unfolding: exact cone surface, measure, flow and folded trace. -/
theorem finite_mirror_unfolding_exists (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E) :
    ∃ X : Type, ∃ mX : MetricSpace X,
      letI := mX
      ∃ sing : Finset X,
        ∃ cX : ChartedSpace Plane (RegularPart X sing),
          letI := cX
          letI : MeasurableSpace X := borel X
          letI : BorelSpace X := ⟨rfl⟩
          ∃ surface : EuclideanConeSurface X sing,
            ∃ μ : FlatMeasures surface.regularFlat,
              ∃ F : RegularGeodesicFlow surface μ,
                Nonempty (FiniteMirrorUnfolding E surface μ F) := by
  exact q32_verified_finite_mirror_unfolding E hGP

namespace FiniteMirrorUnfolding
variable {E : MirrorEnvironment} {surface : EuclideanConeSurface X sing}
  {μ : FlatMeasures surface.regularFlat} {F : RegularGeodesicFlow surface μ}
  (D : FiniteMirrorUnfolding E surface μ F)

/-- Actual positive-time trapping, with no periodicity or convergence assumption. -/
def trapped (R : ℝ) : Set (RegularPhase surface) :=
  {p | ∀ t : ℝ, 0 ≤ t → ‖D.fold (phaseProj surface (F.map t p))‖ ≤ R}

/-- Continuous folded paths reduce this real-time intersection to rational times. -/
theorem trapped_measurable (R : ℝ) : MeasurableSet (D.trapped R) := by
  letI : ProperSpace X := surface.proper
  have hcoord : Measurable (fun p : RegularPhase surface => D.fold (phaseProj surface p)) :=
    D.fold_continuous.measurable.comp
      (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))
  have hmeas (q : ℚ) : MeasurableSet {p : RegularPhase surface |
      ‖D.fold (phaseProj surface (F.map |(q : ℝ)| p))‖ ≤ R} :=
    measurableSet_le (hcoord.comp (F.preserving |(q : ℝ)|).measurable).norm measurable_const
  have heq : D.trapped R = ⋂ q : ℚ, {p : RegularPhase surface |
      ‖D.fold (phaseProj surface (F.map |(q : ℝ)| p))‖ ≤ R} := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iInter.mpr (fun q => hp |(q : ℝ)| (abs_nonneg _))
    · intro hp t ht
      have hclosed : IsClosed {s : ℝ |
          ‖D.fold (phaseProj surface (F.map |s| p))‖ ≤ R} :=
        isClosed_le ((D.folded_path_continuous p).comp continuous_abs).norm continuous_const
      have hsub : Set.range (fun q : ℚ => (q : ℝ)) ⊆ {s : ℝ |
          ‖D.fold (phaseProj surface (F.map |s| p))‖ ≤ R} := by
        rintro _ ⟨q, rfl⟩
        exact Set.mem_iInter.mp hp q
      have htclosure : t ∈ closure (Set.range (fun q : ℚ => (q : ℝ))) :=
        Rat.denseRange_cast t
      have h := closure_minimal hsub hclosed htclosure
      simpa only [Set.mem_setOf_eq, abs_of_nonneg ht] using h
  rw [heq]
  exact MeasurableSet.iInter hmeas

theorem trapped_subset_compact (R : ℝ) :
    D.trapped R ⊆ (phaseProj surface) ⁻¹' (D.fold ⁻¹' Metric.closedBall 0 R) := by
  intro p hp
  have h := hp 0 (le_refl 0)
  simpa only [F.zero, mem_preimage, Metric.mem_closedBall, dist_zero_right] using h

theorem trapped_mass_finite (R : ℝ) : μ.liouville (D.trapped R) < ⊤ := by
  exact lt_of_le_of_lt (measure_mono (D.trapped_subset_compact R))
    (liouville_compact_base_lt_top surface μ
      (D.fold ⁻¹' Metric.closedBall 0 R) (D.fold_ball_compact R))

theorem trapped_indicator_bounded (R : ℝ) :
    MemLp ((D.trapped R).indicator (fun _ => (1 : ℂ))) ∞ μ.liouville := by
  exact MemLp.indicator (D.trapped_measurable R) (memLp_top_const (1 : ℂ))

theorem trapped_indicator_baseCompact (R : ℝ) :
    BaseCompactSupport μ.liouville (phaseProj surface)
      ((D.trapped R).indicator (fun _ => (1 : ℂ))) := by
  refine ⟨D.fold ⁻¹' Metric.closedBall 0 R, D.fold_ball_compact R, ?_⟩
  exact Eventually.of_forall fun p hp =>
    Set.indicator_of_notMem (fun h => hp (D.trapped_subset_compact R h)) _

/-- Finite measure, positive-time forward inclusion and invertible preservation
give invariance for each real time.  This is the finite-volume step of §3.2. -/
theorem trapped_indicator_flowInvariant (R : ℝ)
    (hfinite : μ.liouville (D.trapped R) < ⊤) :
    FlowInvariant F ((D.trapped R).indicator (fun _ => (1 : ℂ))) := by
  have hpos (t : ℝ) (ht : 0 ≤ t) :
      (fun p => (D.trapped R).indicator (fun _ => (1 : ℂ)) (F.map t p)) =ᵐ[μ.liouville]
        (D.trapped R).indicator (fun _ => (1 : ℂ)) := by
    have hsubset : D.trapped R ⊆ F.map t ⁻¹' D.trapped R := by
      intro p hp u hu
      simpa only [F.add] using hp (u + t) (add_nonneg hu ht)
    have hmeasure : μ.liouville (F.map t ⁻¹' D.trapped R) = μ.liouville (D.trapped R) :=
      (F.preserving t).measure_preimage (D.trapped_measurable R).nullMeasurableSet
    have hsets : D.trapped R =ᵐ[μ.liouville] F.map t ⁻¹' D.trapped R :=
      ae_eq_of_subset_of_measure_ge hsubset (le_of_eq hmeasure)
        (D.trapped_measurable R).nullMeasurableSet
        (by rw [hmeasure]; exact hfinite.ne)
    filter_upwards [hsets] with p hp
    change (p ∈ D.trapped R) = (F.map t p ∈ D.trapped R) at hp
    change (if F.map t p ∈ D.trapped R then (1 : ℂ) else 0) =
      (if p ∈ D.trapped R then (1 : ℂ) else 0)
    rw [← hp]
  intro t
  by_cases ht : 0 ≤ t
  · exact hpos t ht
  · have hneg := hpos (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    have hpull := (F.preserving t).quasiMeasurePreserving.ae hneg
    filter_upwards [hpull] with p hp
    have hcancel : F.map (-t) (F.map t p) = p := by
      rw [← F.add, neg_add_cancel, F.zero]
    rw [hcancel] at hp
    exact hp.symm

/-- The actual call from the finite mirror argument into Theorem 2.1. -/
theorem ae_not_trapped (R : ℝ) : ∀ᵐ p ∂μ.liouville, p ∉ D.trapped R := by
  have hzero := compact_support_rigidity surface μ F
    ((D.trapped R).indicator (fun _ => (1 : ℂ)))
    (D.trapped_indicator_bounded R) (D.trapped_indicator_baseCompact R)
    (D.trapped_indicator_flowInvariant R (D.trapped_mass_finite R))
  filter_upwards [hzero] with p hp
  intro htrapped
  simpa [Set.indicator_of_mem htrapped] using hp

/-- Countably many integer bounds exhaust all bounded positive trajectories. -/
theorem ae_folded_unbounded :
    ∀ᵐ p ∂μ.liouville, ∀ n : ℕ, ∃ t : ℝ≥0,
      (n : ℝ) < ‖D.fold (phaseProj surface (F.map (t : ℝ) p))‖ := by
  have hall : ∀ᵐ p ∂μ.liouville, ∀ n : ℕ, p ∉ D.trapped (n : ℝ) :=
    ae_all_iff.mpr (fun n => D.ae_not_trapped (n : ℝ))
  filter_upwards [hall] with p hp
  intro n
  by_contra h
  apply hp n
  intro t ht
  exact le_of_not_gt (fun hlt => h ⟨⟨t, ht⟩, hlt⟩)

include D in
/-- Transfer the proved a.e. escape on the double through the actual lift and
the independent physical GlobalTrace specification. -/
theorem ae_globalTrace_escape :
    ∀ᵐ z ∂physicalPhaseMeasure, InUnboundedComponent E z.1 →
      ∃ Y : ℝ≥0 → Plane, Billiard.GlobalTrace E z Y ∧
        ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < ‖Y t‖ := by
  have hgood : ∀ᵐ p ∂μ.liouville, p ∈ F.good :=
    ae_iff.mpr F.good_conull
  have hpull := D.lift_quasiMeasurePreserving.ae (hgood.and D.ae_folded_unbounded)
  have hphysical := (ae_restrict_iff' D.region_measurable).mp hpull
  filter_upwards [hphysical] with z hz
  intro hU
  exact ⟨_, D.folded_trace z hU (hz hU).1, (hz hU).2⟩

end FiniteMirrorUnfolding

/-- Paper Theorem 3.1 in the independent physical-trajectory language.
Finite geometry is constructed internally; no rigidity or escape hypothesis
is added to the user-facing theorem. -/
theorem finite_globalTrace_escape (E : MirrorEnvironment) [Finite E.Index]
    (hGP : GeneralPosition E) :
    ∀ᵐ z ∂physicalPhaseMeasure, InUnboundedComponent E z.1 →
      ∃ Y : ℝ≥0 → Plane, Billiard.GlobalTrace E z Y ∧
        ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < ‖Y t‖ := by
  obtain ⟨Y, mY, hmodel⟩ := finite_mirror_unfolding_exists E hGP
  letI := mY
  obtain ⟨s, cY, hmodel⟩ := hmodel
  letI := cY
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨surface, μ, F, ⟨D⟩⟩ := hmodel
  exact D.ae_globalTrace_escape

#print axioms FiniteMirrorUnfolding.ae_not_trapped
#print axioms FiniteMirrorUnfolding.trapped_measurable
#print axioms FiniteMirrorUnfolding.trapped_indicator_bounded
#print axioms FiniteMirrorUnfolding.trapped_indicator_flowInvariant
#print axioms finite_globalTrace_escape

end Q32.Geometry

#print axioms Q32.Geometry.finite_mirror_unfolding_exists
