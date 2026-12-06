import ParallelWeakLocalConvolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Selected, explicitly recompiled planar convolution facts from the read-only
reference ../lean/src. No old geometry, random model, or analytic conclusion is
imported. The functions below use the actual planar Lebesgue measure. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal Convolution Pointwise

namespace Q32.FlatSurface.ParallelWeakLocal
/-- First establish approximation uniformly for a compactly supported continuous input;
its support after smoothing remains in one fixed compact set. -/
private theorem tendsto_planeSmooth_compact (g : ℂ → ℂ) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun δ : ℝ => eLpNorm (fun z => planeSmooth δ g z - g z) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  let K : Set ℂ := Metric.closedBall 0 1 + tsupport g
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).add hgc
  let C : ℝ≥0∞ := (volume : Measure ℂ) K ^ (1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  have hmul : Tendsto (fun η : ℝ => ENNReal.ofReal η * C) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (show Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.mul_const hi (b := C) (Or.inr hC)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨η, hηC, hηpos⟩ :=
    ((ENNReal.tendsto_nhds_zero.mp hmul ε hε).and self_mem_nhdsWithin).exists
  have hη : 0 < η := hηpos
  have huc : UniformContinuous g := hg.uniformContinuous_of_tendsto_cocompact hgc.is_zero_at_infty
  obtain ⟨r, hr, hrg⟩ := (Metric.uniformContinuous_iff.mp huc) η hη
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min r 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < min r 1 from lt_min hr zero_lt_one))
  filter_upwards [self_mem_nhdsWithin, hlt] with δ hδ hδr
  have hδpos : 0 < δ := hδ
  have hδr' : δ < r := lt_of_lt_of_le hδr (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδr (min_le_right _ _)).le
  have hks : Function.support (planeKernelScaled δ) ⊆ Metric.ball (0 : ℂ) r := by
    intro y hy
    have hy' := planeKernelScaled_tsupport δ hδpos (subset_tsupport _ hy)
    simp only [Metric.mem_closedBall, dist_zero_right] at hy'
    simpa only [Metric.mem_ball, dist_zero_right] using hy'.trans_lt hδr'
  have hbound : ∀ z, dist (planeSmooth δ g z) (g z) ≤ η := by
    intro z
    have hh := dist_convolution_le (μ := (volume : Measure ℂ)) (g := g)
      (x₀ := z) (z₀ := g z) hη.le hks (planeKernelScaled_nonneg δ hδpos)
      (planeKernelScaled_integral δ hδpos) hg.aestronglyMeasurable (by
        intro x hx
        exact (hrg hx).le)
    simpa only [planeSmooth_eq_planeConvolution, planeConvolution_eq_convolution] using hh
  have hgs : Function.support g ⊆ K := by
    intro z hz
    exact ⟨0, by simp, z, subset_tsupport _ hz, by simp⟩
  have hss : Function.support (planeSmooth δ g) ⊆ K := by
    intro z hz
    have hz' := tsupport_planeSmooth_subset δ hδpos g (tsupport g) hgc
      (subset_tsupport g) (subset_tsupport _ hz)
    obtain ⟨x, hx, hzx⟩ := hz'
    refine ⟨z - x, ?_, x, hx, sub_add_cancel z x⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hzx.trans hδ1
  have he := eLpNorm_sub_le_of_dist_bdd (p := 2) (s := K) (volume : Measure ℂ)
    (by norm_num) hK.isClosed.measurableSet hη.le hbound hss hgs
  exact he.trans hηC

/-- Linearity on actual L² representatives, using slice integrability rather than
assigning any meaning to divergent Bochner integrals. -/
private theorem planeSmooth_sub_of_memLp (δ : ℝ) (hδ : 0 < δ) (f g : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) (hg : MemLp g 2 volume) :
    planeSmooth δ (f - g) = planeSmooth δ f - planeSmooth δ g := by
  funext z
  simp only [planeSmooth, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_planeSmooth_slice δ hδ f hf z)
    (integrable_planeSmooth_slice δ hδ g hg z)

set_option maxHeartbeats 800000 in
private theorem eLpNorm_planeSmooth_error_le (δ : ℝ) (hδ : 0 < δ) (f g : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) (hg : MemLp g 2 volume) :
    eLpNorm (planeSmooth δ f - f) 2 volume ≤
      (eLpNorm (f-g) 2 volume + eLpNorm (planeSmooth δ g - g) 2 volume) +
        eLpNorm (f-g) 2 volume := by
  have hsf := memLp_planeSmooth δ hδ f hf
  have hsg := memLp_planeSmooth δ hδ g hg
  have hfg := hf.sub hg
  have ha := hsf.sub hsg
  have hb := hsg.sub hg
  have hc := hg.sub hf
  have hident : planeSmooth δ f - f =
      ((planeSmooth δ f - planeSmooth δ g) + (planeSmooth δ g - g)) + (g-f) := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  rw [hident]
  calc
    eLpNorm _ 2 volume ≤
        eLpNorm ((planeSmooth δ f - planeSmooth δ g) + (planeSmooth δ g - g)) 2 volume +
          eLpNorm (g-f) 2 volume :=
      eLpNorm_add_le (p := 2) (μ := volume) (ha.add hb).aestronglyMeasurable hc.aestronglyMeasurable (by norm_num)
    _ ≤ (eLpNorm (planeSmooth δ f - planeSmooth δ g) 2 volume +
          eLpNorm (planeSmooth δ g - g) 2 volume) + eLpNorm (g-f) 2 volume :=
      add_le_add (eLpNorm_add_le (p := 2) (μ := volume) ha.aestronglyMeasurable hb.aestronglyMeasurable (by norm_num)) le_rfl
    _ ≤ (eLpNorm (f-g) 2 volume + eLpNorm (planeSmooth δ g - g) 2 volume) +
          eLpNorm (f-g) 2 volume := by
      rw [eLpNorm_sub_comm g f]
      gcongr
      rw [← planeSmooth_sub_of_memLp δ hδ f g hf hg]
      exact eLpNorm_planeSmooth_two_le δ hδ (f-g) hfg

/-- The normalized actual plane mollifier is a strong L² approximate identity on
all of L², without a global L¹ assumption. -/
theorem tendsto_planeSmooth_L2 (f : ℂ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℂ)) :
    Tendsto (fun δ : ℝ => eLpNorm (fun z => planeSmooth δ f z - f z) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let ε₀ : ℝ≥0∞ := min ε 1
  have hε₀pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀top : ε₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  let R : ℝ := ε₀.toReal
  have hR : 0 < R := ENNReal.toReal_pos hε₀pos.ne' hε₀top
  have hη : 0 < R / 3 := by positivity
  obtain ⟨g, hgc, hfg, hgs, hg⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hη).ne'
  have hlim := tendsto_planeSmooth_compact g hgs hgc
  have hevent := ENNReal.tendsto_nhds_zero.mp hlim (ENNReal.ofReal (R / 3))
    (ENNReal.ofReal_pos.mpr hη)
  filter_upwards [self_mem_nhdsWithin, hevent] with δ hδ hδg
  change eLpNorm (planeSmooth δ g - g) 2 volume ≤ ENNReal.ofReal (R / 3) at hδg
  calc
    eLpNorm (fun z => planeSmooth δ f z - f z) 2 volume ≤
        (eLpNorm (f-g) 2 volume + eLpNorm (planeSmooth δ g - g) 2 volume) +
          eLpNorm (f-g) 2 volume := eLpNorm_planeSmooth_error_le δ hδ f g hf hg
    _ ≤ (ENNReal.ofReal (R / 3) + ENNReal.ofReal (R / 3)) + ENNReal.ofReal (R / 3) := by
      gcongr
    _ = ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) hη.le]
      congr 1
      ring
    _ = ε₀ := ENNReal.ofReal_toReal hε₀top
    _ ≤ ε := min_le_left ε 1



end Q32.FlatSurface.ParallelWeakLocal
