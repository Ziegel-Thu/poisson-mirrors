import Q32AuxDiskSafeCover
import Q32PositionKernelCommute
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem flow_base_dist_le (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t : ℝ) (q : RegularPhase surface) :
    dist (phaseProj surface (F.map t q)) (phaseProj surface q) ≤ |t| := by
  simpa [F.zero,Real.dist_eq] using
    (regularFlow_phaseProj_lipschitz surface μ F q).dist_le_mul t 0

/-- A genuine strong derivative of a compactly supported field with a cone
clearance collar passes through every fixed-scale unit-support position
kernel. The constants depend only on the surface and the compact support. -/
theorem safeKernel_hasDerivAt (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hsing : sing.Nonempty) (K : Set X) (hK : IsCompact K) :
    ∃ L δ₀ : ℝ, 0 < L ∧ 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (k : Plane → ℝ) (hk : Integrable k volume), (∀ z, 1 < ‖z‖ → k z = 0) →
      ∀ (a b : PhaseL2 surface μ),
        (∀ᵐ q ∂μ.liouville, q ∉ {q | phaseProj surface q ∈ K ∧
            L*δ < coneClearance surface q} → a q = 0) →
        HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0 →
        HasDerivAt (fun t : ℝ => koopman surface μ F t
            (positionKernelAverage surface μ F k (-δ) a))
          (positionKernelAverage surface μ F k (-δ) b) 0 := by
  letI : ProperSpace X := surface.proper
  obtain ⟨r,hr,hKr⟩ := hK.exists_isCompact_cthickening
  obtain ⟨A,ε,hA,hε,hcov⟩ := compact_auxDisk_safeCover surface hsing
    (Metric.cthickening r K) hKr
  let L := A + 2
  refine ⟨L, min ε (r/2), by dsimp [L]; positivity, lt_min hε (half_pos hr), ?_⟩
  intro δ hδ hδ₀ k hk hunit a b ha hder
  have heps : δ < ε := hδ₀.trans_le (min_le_left _ _)
  have hrδ : 2*δ ≤ r := by linarith [hδ₀.trans_le (min_le_right ε (r/2))]
  let D : Set (RegularPhase surface) := {q | phaseProj surface q ∈ K ∧ L*δ < coneClearance surface q}
  let S : Set (RegularPhase surface) := {q |
    phaseProj surface q ∈ Metric.cthickening (2*δ) K ∧ A*δ < coneClearance surface q}
  apply positionKernelAverage_hasDerivAt_of_eventual_commutation surface μ F k hk (-δ) a b hder
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  filter_upwards [ht] with t ht
  have hρ : |t| + |-δ| < 4*δ := by rw [abs_neg,abs_of_pos hδ]; linarith
  refine positionKernel_koopman_commute_supported surface μ F S D t (-δ) (4*δ) hρ
    k hk hunit ?_ a ha ?_
  · intro q hq
    exact hcov (directionProj surface.regularFlat q)
      (Metric.cthickening_mono hrδ K hq.1) δ hδ heps hq.2
  · intro z hz q hq
    let s := (-δ)*‖z‖
    have hs : |s| ≤ δ := by
      rw [show |s| = δ * ‖z‖ by
        simp [s,abs_mul,abs_of_pos hδ,abs_of_nonneg (norm_nonneg _)]]
      exact mul_le_of_le_one_right hδ.le hz
    let u := positionShiftMap surface μ F s z.arg (F.map t q)
    let v := F.map t (positionShiftMap surface μ F s z.arg q)
    have hu : dist (phaseProj surface u) (phaseProj surface q) ≤ 2*δ := by
      have h1 := positionShiftMap_base_dist_le surface μ F s z.arg (F.map t q)
      have h2 := flow_base_dist_le surface μ F t q
      exact (dist_triangle _ (phaseProj surface (F.map t q)) _).trans (by linarith)
    have hv : dist (phaseProj surface v) (phaseProj surface q) ≤ 2*δ := by
      have h1 := flow_base_dist_le surface μ F t (positionShiftMap surface μ F s z.arg q)
      have h2 := positionShiftMap_base_dist_le surface μ F s z.arg q
      exact (dist_triangle _ (phaseProj surface (positionShiftMap surface μ F s z.arg q)) _).trans
        (by linarith)
    have hw (w : RegularPhase surface)
        (hd : dist (phaseProj surface w) (phaseProj surface q) ≤ 2*δ) : w ∉ D := by
      intro hw
      apply hq
      have hclr := (Metric.lipschitz_infDist_pt (↑sing : Set X)).dist_le_mul
        (phaseProj surface w) (phaseProj surface q)
      simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hclr
      have hdiff : coneClearance surface w - coneClearance surface q ≤ 2*δ :=
        (le_abs_self _).trans (hclr.trans hd)
      refine ⟨Metric.mem_cthickening_of_dist_le _ _ _ K hw.1 (by rwa [dist_comm]),?_⟩
      have hwL : L*δ < coneClearance surface w := hw.2
      dsimp [L] at hwL
      change A*δ < coneClearance surface q
      linarith
    exact ⟨hw u hu, hw v hv⟩

#print axioms safeKernel_hasDerivAt
end Q32.FlatSurface.FourierParallel
