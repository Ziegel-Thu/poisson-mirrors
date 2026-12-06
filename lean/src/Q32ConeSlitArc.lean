import Q32ConeRadialGeodesics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set
open scoped Topology NNReal ENNReal unitInterval
namespace Q32Legacy

/-- Though the cone distance saturates at the diameter through the vertex,
an angular arc at fixed radius never costs more than radius times angle. -/
theorem q32_cone_fixedRadius_dist_le (β : ℝ) (hβ : 0 < β)
    [Fact (0 < 2*β)] (ρ : ℝ≥0) {u v : ℝ} (hu : u ∈ Icc 0 β) (hv : v ∈ Icc 0 β) :
    dist (coneRawMk (2*β) ρ (u : AddCircle (2*β)))
      (coneRawMk (2*β) ρ (v : AddCircle (2*β))) ≤ (ρ : ℝ)*dist u v := by
  have huvd : |u-v| ≤ (2*β)/2 := by
    rw [abs_le]
    exact ⟨by linarith [hu.1,hv.2],by linarith [hv.1,hu.2]⟩
  have hd : dist (u : AddCircle (2*β)) (v : AddCircle (2*β)) = |u-v| := by
    rw [dist_eq_norm,← QuotientAddGroup.mk_sub]
    apply (AddCircle.norm_coe_eq_abs_iff (2*β) (ne_of_gt (mul_pos two_pos hβ))).2
    simpa [abs_of_pos (mul_pos two_pos hβ)] using huvd
  let t := min Real.pi |u-v|
  have ht0 : 0 ≤ t := le_min Real.pi_pos.le (abs_nonneg _)
  have ht1 : t ≤ |u-v| := min_le_right _ _
  have hc : Real.cos t = 1-2*(Real.sin (t/2))^2 := by
    have h := Real.cos_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  have hρ := NNReal.coe_nonneg ρ
  rw [coneRaw_dist_eq,coneRawDist_mk,hd,Real.dist_eq]
  change Real.sqrt ((ρ : ℝ)^2+(ρ : ℝ)^2-2*(ρ : ℝ)*(ρ : ℝ)*Real.cos t) ≤ (ρ : ℝ)*|u-v|
  rw [hc,show (ρ : ℝ)^2+(ρ : ℝ)^2-2*(ρ : ℝ)*(ρ : ℝ)*(1-2*(Real.sin (t/2))^2) =
    (2*(ρ : ℝ)*Real.sin (t/2))^2 by ring,Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*(ρ : ℝ))]
  calc
    _ ≤ (2*(ρ : ℝ)) * |t/2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = (ρ : ℝ)*t := by rw [abs_of_nonneg (by positivity : 0 ≤ t/2)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht1 hρ

def q32_coneAngularPath (β : ℝ) [Fact (0 < 2*β)] (ρ : ℝ≥0) (u v : ℝ) :
    Path (coneRawMk (2*β) ρ (u : AddCircle (2*β))) (coneRawMk (2*β) ρ (v : AddCircle (2*β))) where
  toFun t := coneRawMk (2*β) ρ ((Path.segment u v t : ℝ) : AddCircle (2*β))
  continuous_toFun := coneRawMk_continuous.comp
    (continuous_const.prodMk ((AddCircle.continuous_mk' (2*β)).comp (Path.segment u v).continuous))
  source' := by simp
  target' := by simp

theorem q32_coneAngularPath_length (β : ℝ) (hβ : 0 < β)
    [Fact (0 < 2*β)] (ρ : ℝ≥0) {u v : ℝ} (hu : u ∈ Icc 0 β) (hv : v ∈ Icc 0 β) :
    pathELength (q32_coneAngularPath β ρ u v) ≤ (ρ : ℝ≥0∞) * edist u v := by
  let f (w : ℝ) := coneRawMk (2*β) ρ (w : AddCircle (2*β))
  have hL : LipschitzOnWith ρ f (Icc 0 β) :=
    LipschitzOnWith.of_dist_le_mul (fun _ h1 _ h2 => q32_cone_fixedRadius_dist_le β hβ ρ h1 h2)
  have hm : MapsTo (Path.segment u v) univ (Icc 0 β) := by
    intro t _
    apply (convex_Icc (𝕜 := ℝ) 0 β).segment_subset hu hv
    rw [← Path.range_segment]
    exact ⟨t,rfl⟩
  have h := hL.comp_eVariationOn_le (g := fun t => Path.segment u v t) (s := univ) hm
  change pathELength (q32_coneAngularPath β ρ u v) ≤ (ρ : ℝ≥0∞) * pathELength (Path.segment u v) at h
  rwa [pathELength_segment] at h

theorem q32_coneAngularPath_mem_openWedge (β : ℝ) [Fact (0 < 2*β)]
    (ρ : ℝ≥0) (hρ : 0 < ρ) {u v : ℝ} (hu : u ∈ Ioo 0 β) (hv : v ∈ Ioo 0 β)
    (t : unitInterval) :
    q32_coneAngularPath β ρ u v t ∈ coneWedgeOpenSet β ∧
      coneRawRadius (q32_coneAngularPath β ρ u v t) = ρ := by
  have hseg : Path.segment u v t ∈ Ioo 0 β := by
    apply (convex_Ioo (𝕜 := ℝ) 0 β).segment_subset hu hv
    rw [← Path.range_segment]
    exact ⟨t,rfl⟩
  exact ⟨⟨ρ,hρ,Path.segment u v t,hseg,rfl⟩,rfl⟩

#print axioms q32_coneAngularPath_length
#print axioms q32_coneAngularPath_mem_openWedge
end Q32Legacy
