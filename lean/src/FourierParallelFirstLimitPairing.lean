import FourierParallelFlowCore

/-! Candidate port of the skew-generator argument to the production Q32
direction bundle. The cutoff hypotheses are exposed, not inserted in the
original theorem. No strong continuity or skew-adjointness is assumed. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem firstLimit_koopman_zero
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (v : PhaseL2 surface μ) :
    koopman surface μ F 0 v = v := by
  change Lp.compMeasurePreserving (F.map 0) (F.preserving 0) v = v
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (F.preserving 0)] with z hz
  simpa only [Function.comp_apply, F.zero] using hz

theorem firstLimit_generator_skew
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ) (a g da dg : PhaseL2 surface μ)
    (ha : HasDerivAt (fun t : ℝ => koopman surface μ F t a) da 0)
    (hg : HasDerivAt (fun t : ℝ => koopman surface μ F t g) dg 0) :
    firstLinearPairing surface μ da g = - firstLinearPairing surface μ a dg := by
  have hpres : (fun t : ℝ => inner ℂ (koopman surface μ F t g)
      (koopman surface μ F t a)) = fun _ : ℝ => inner ℂ g a :=
    funext fun t => (koopman surface μ F t).inner_map_map g a
  have h := hg.inner ℂ ha
  rw [hpres] at h
  have heq := h.unique (hasDerivAt_const (0 : ℝ) (inner ℂ g a))
  rw [firstLimit_koopman_zero surface μ F g, firstLimit_koopman_zero surface μ F a] at heq
  exact add_eq_zero_iff_eq_neg.mp (by
    simpa only [firstLinearPairing, add_comm] using heq)

theorem firstLimit_endpoint_pairing_bound
    (surface : EuclideanConeSurface X sing) (μ : FlatMeasures surface.regularFlat)
    (F : RegularGeodesicFlow surface μ)
    (a g da dg ysU ysB : PhaseL2 surface μ) (D : ℝ)
    (ha : HasDerivAt (fun t : ℝ => koopman surface μ F t a) da 0)
    (hg : HasDerivAt (fun t : ℝ => koopman surface μ F t g) dg 0)
    (hleft : firstLinearPairing surface μ ysB g = firstLinearPairing surface μ da g)
    (hright : firstLinearPairing surface μ a dg = firstLinearPairing surface μ ysU dg)
    (hD : ‖dg‖ ≤ D) :
    ‖firstLinearPairing surface μ ysB g‖ ≤ ‖ysU‖ * D := by
  rw [hleft, firstLimit_generator_skew surface μ F a g da dg ha hg, hright, norm_neg]
  exact (norm_inner_le_norm dg ysU).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hD (norm_nonneg ysU))

#print axioms firstLimit_koopman_zero
#print axioms firstLimit_generator_skew
#print axioms firstLimit_endpoint_pairing_bound

end Q32.FlatSurface.FourierParallel
