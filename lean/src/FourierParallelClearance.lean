import FlatSupportConeQuadratic
import FlatSupportGeometry
import FourierParallelOrbitMetric
import AnalysisLimitsGrid
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- Distance in the completed surface to the actual set of cone points.
As in Mathlib, this real-valued expression is used for nonempty cone sets;
the no-cone branch uses the uncut flow. -/
def coneClearance (surface : EuclideanConeSurface X sing) (z : RegularPhase surface) : ℝ :=
  Metric.infDist (phaseProj surface z) (↑sing : Set X)

theorem coneClearance_measurable (surface : EuclideanConeSurface X sing) :
    Measurable (coneClearance surface) := by
  letI : ProperSpace X := surface.proper
  exact
  (Metric.lipschitz_infDist_pt (↑sing : Set X)).continuous.measurable.comp
    (measurable_subtype_coe.comp (directionProj_measurable surface.regularFlat))

theorem coneClearance_along_flow_lipschitz
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (z : RegularPhase surface) :
    LipschitzWith 1 (fun t : ℝ => coneClearance surface (F.map t z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h₁ := (Metric.lipschitz_infDist_pt (↑sing : Set X)).dist_le_mul
    (phaseProj surface (F.map a z)) (phaseProj surface (F.map b z))
  have h₂ := (regularFlow_phaseProj_lipschitz surface μ F z).dist_le_mul a b
  simp only [coneClearance, NNReal.coe_one, one_mul] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- The manuscript's finite-grid estimate for the actual Q32 flow. The only
geometric estimate still passed in is the quadratic mass of a static tube. -/
theorem regularFlow_bad_clearance_mass
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (_hsing : sing.Nonempty)
    (T δ L C : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (hC : 0 ≤ C)
    (harea : μ.liouville {z | coneClearance surface z ≤ (L + 1) * δ} ≤
      ENNReal.ofReal (C * δ ^ 2)) :
    μ.liouville {z | ∃ t ∈ Icc 0 T, coneClearance surface (F.map t z) ≤ L * δ} ≤
      ENNReal.ofReal (2 * C * (T * δ + δ ^ 2)) := by
  apply analysisLimitsGrid_bad_segment_measure μ.liouville F.map F.preserving
    (coneClearance surface) (coneClearance_measurable surface) _ T δ L C hT hδ hC harea
  intro z
  exact coneClearance_along_flow_lipschitz surface μ F z

/-- Quadratic tube control on the actual phase measure for all radii below
every metric cone chart radius. The coefficient is independent of the radius. -/
theorem coneClearance_liouville_quadratic
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (hsing : sing.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b > 0,
      (∀ p : {x : X // x ∈ sing}, b < (surface.cone p).radius) →
      μ.liouville {z | coneClearance surface z ≤ b} ≤ ENNReal.ofReal (C * b ^ 2) := by
  classical
  let I := {x : X // x ∈ sing}
  let c (p : I) : ℝ := (planeAreaScale : ℝ) * (4 * (surface.cone p).angle)
  have hc (p : I) : 0 ≤ c p := by
    dsimp [c]
    exact mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by norm_num) (surface.cone p).angle_pos.le)
  refine ⟨∑ p : I, c p, Finset.sum_nonneg (fun p _ => hc p), ?_⟩
  intro b hb hbN
  let A : Set X := {x | Metric.infDist x (↑sing : Set X) ≤ b}
  have hA : MeasurableSet A := measurableSet_le
    (Metric.lipschitz_infDist_pt (↑sing : Set X)).continuous.measurable measurable_const
  change μ.liouville (phaseProj surface ⁻¹' A) ≤ _
  rw [surfaceLiouville_base_mass surface μ A hA, surfaceArea_eq_smul_hausdorff surface μ]
  change (planeAreaScale : ℝ≥0∞) *
    (Measure.hausdorffMeasure 2 : Measure (RegularPart X sing))
      ((Subtype.val : RegularPart X sing → X) ⁻¹' A) ≤ _
  have hpre := (isometry_subtype_coe : Isometry (Subtype.val : RegularPart X sing → X)).hausdorffMeasure_preimage (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) A
  have hsub : A ⊆ ⋃ p : I, Metric.closedBall p.val b := by
    intro x hx
    have hnon : (↑sing : Set X).Nonempty := hsing
    obtain ⟨y, hy, hy'⟩ :=
      sing.finite_toSet.isCompact.exists_infDist_eq_dist hnon x
    apply Set.mem_iUnion.mpr
    exact ⟨⟨y, hy⟩, Metric.mem_closedBall.mpr (hy' ▸ hx)⟩
  have hbound : (Measure.hausdorffMeasure 2 : Measure X) A ≤
      ∑ p : I, ENNReal.ofReal ((4 * (surface.cone p).angle) * b ^ 2) := by
    refine (measure_mono hsub).trans (measure_iUnion_le _ |>.trans ?_)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun p _ =>
      cone_closedBall_hausdorff_quadratic (surface.cone p) b hb (hbN p)
  refine (mul_le_mul_left' (hpre.le.trans ((measure_mono inter_subset_left).trans hbound)) _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_le_sum
    intro p _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [c]
    ring_nf
    exact le_rfl
  · intro p _
    exact mul_nonneg (hc p) (sq_nonneg b)

/-- The quantitative loss in the manuscript at T = s/δ, now with the
static area estimate proved from the supplied cone atlas and Liouville law. -/
theorem regularFlow_bad_clearance_time_average_scale
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (hsing : sing.Nonempty)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 < s → 0 < δ →
      (∀ p : {x : X // x ∈ sing}, (L + 1) * δ < (surface.cone p).radius) →
      μ.liouville {z | ∃ t ∈ Icc 0 (s / δ),
        coneClearance surface (F.map t z) ≤ L * δ} ≤
        ENNReal.ofReal (C * (s + δ ^ 2)) := by
  obtain ⟨C, hC, harea⟩ := coneClearance_liouville_quadratic surface μ hsing
  have hL' : 0 < L + 1 := by positivity
  refine ⟨2 * (C * (L + 1) ^ 2), by positivity, ?_⟩
  intro s δ hs hδ hbN
  have hB := harea ((L + 1) * δ) (mul_pos hL' hδ) hbN
  rw [show C * ((L + 1) * δ) ^ 2 = (C * (L + 1) ^ 2) * δ ^ 2 by ring] at hB
  have hh := regularFlow_bad_clearance_mass surface μ F hsing (s / δ) δ L
    (C * (L + 1) ^ 2) (div_nonneg hs.le hδ.le) hδ (by positivity) hB
  rwa [div_mul_cancel₀ s hδ.ne'] at hh

#print axioms regularFlow_bad_clearance_time_average_scale
#print axioms coneClearance_liouville_quadratic
#print axioms regularFlow_bad_clearance_mass
end Q32.FlatSurface.FourierParallel
