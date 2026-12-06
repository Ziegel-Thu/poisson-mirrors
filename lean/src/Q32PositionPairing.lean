import Q32SafeKernelGenerator

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem positionShift_cancel (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t β : ℝ) (a : PhaseL2 surface μ) :
    positionShift surface μ F t β (positionShift surface μ F (-t) β a) = a := by
  let P := positionShiftMap surface μ F t β
  let P' := positionShiftMap surface μ F (-t) β
  have h := (positionShiftMap_measurePreserving surface μ F t β).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [positionShift_coe_ae surface μ F t β (positionShift surface μ F (-t) β a),
    h.ae_eq_comp (positionShift_coe_ae surface μ F (-t) β a)] with q hq hq'
  change _ = a q
  rw [hq]
  change positionShift surface μ F (-t) β a (P q) = a q
  change positionShift surface μ F (-t) β a (P q) = a (P' (P q)) at hq'
  rw [hq']
  congr 1
  dsimp only [P, P', positionShiftMap]
  simp only [← fiberRotate_add, ← Real.Angle.coe_add, add_neg_cancel, Real.Angle.coe_zero,
    fiberRotate_zero, ← F.add, neg_add_cancel, F.zero]

theorem positionShift_inner (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (t β : ℝ) (a b : PhaseL2 surface μ) :
    inner ℂ b (positionShift surface μ F t β a) =
      inner ℂ (positionShift surface μ F (-t) β b) a := by
  have hi := (positionShift surface μ F t β).inner_map_map
    (positionShift surface μ F (-t) β b) a
  rwa [positionShift_cancel] at hi

theorem positionKernelAverage_inner (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (k : Plane → ℝ) (hk : Integrable k volume) (δ : ℝ) (a b : PhaseL2 surface μ) :
    inner ℂ b (positionKernelAverage surface μ F k δ a) =
      inner ℂ (positionKernelAverage surface μ F k (-δ) b) a := by
  let A (z : Plane) := k z • positionShift surface μ F (δ * ‖z‖) z.arg a
  let B (z : Plane) := k z • positionShift surface μ F ((-δ) * ‖z‖) z.arg b
  have hA : Integrable A volume := positionKernel_integrable_orbit surface μ F k hk δ a
  have hB : Integrable B volume := positionKernel_integrable_orbit surface μ F k hk (-δ) b
  change inner ℂ b (∫ z, A z) = inner ℂ (∫ z, B z) a
  rw [← integral_inner (𝕜 := ℂ) hA b]
  have hleft : inner ℂ (∫ z, B z) a = ∫ z, inner ℂ (B z) a := by
    have h := congrArg (starRingEnd ℂ) (integral_inner (𝕜 := ℂ) hB a)
    simpa only [← integral_conj, inner_conj_symm] using h.symm
  rw [hleft]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    simp only [A, B, inner_smul_right_eq_smul, inner_smul_left_eq_smul, neg_mul]
    rw [positionShift_inner])

theorem positionDerivativeWeight_vanishes_outside_unit (v z : Plane) (hz : 1 < ‖z‖) :
    positionDerivativeWeight v z = 0 := by
  have ho : z ∉ tsupport planeKernel := by
    intro h
    have hh := planeKernel_tsupport h
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    exact (not_le_of_gt hz) hh
  simp [positionDerivativeWeight,fderiv_of_notMem_tsupport ℝ ho]

/-- The first-limit skew pairing can differentiate the smoothed good
average rather than the parity tail. Only the tail's own strong derivative
is assumed; no cutoff of its transverse derivative enters this argument. -/
theorem safeKernel_generator_pairing_bound (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hsing : sing.Nonempty) (K : Set X) (hK : IsCompact K) :
    ∃ L δ₀ : ℝ, 0 < L ∧ 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u B a b : PhaseL2 surface μ) (v : Plane),
        (∀ᵐ q ∂μ.liouville, q ∉ {q | phaseProj surface q ∈ K ∧
            L*δ < coneClearance surface q} → a q = 0) →
        HasDerivAt (fun t : ℝ => koopman surface μ F t u) B 0 →
        HasDerivAt (fun t : ℝ => koopman surface μ F t a) b 0 →
        ‖firstLinearPairing surface μ B
          (positionKernelAverage surface μ F (positionDerivativeWeight v) (-δ) a)‖ ≤
          ‖positionKernelAverage surface μ F (positionDerivativeWeight v) δ u‖ * ‖b‖ := by
  obtain ⟨L,δ₀,hL,hδ₀,hker⟩ := safeKernel_hasDerivAt surface μ F hsing K hK
  refine ⟨L,δ₀,hL,hδ₀,?_⟩
  intro δ hδ hd u B a b v ha hu hb
  let k := positionDerivativeWeight v
  have hk := positionDerivativeWeight_integrable v
  let ka := positionKernelAverage surface μ F k (-δ) a
  let kb := positionKernelAverage surface μ F k (-δ) b
  have hkb := hker δ hδ hd k hk (positionDerivativeWeight_vanishes_outside_unit v) a b ha hb
  have hs := firstLimit_generator_skew surface μ F u ka B kb hu hkb
  change ‖firstLinearPairing surface μ B ka‖ ≤ _
  rw [hs, norm_neg]
  change ‖inner ℂ (positionKernelAverage surface μ F k (-δ) b) u‖ ≤ _
  rw [← inner_conj_symm, RCLike.norm_conj,
    positionKernelAverage_inner surface μ F k hk (-δ) b u, neg_neg]
  exact (norm_inner_le_norm _ _)

/-- A family of good averages with O(δ) endpoint derivatives at fixed s
has vanishing transverse test pairing after removing the derivative scale.
The only tail input is the actual graph relation Xu=B. -/
theorem safeKernel_scaled_pairing_tendsto (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hsing : sing.Nonempty) (K : Set X) (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (u B : PhaseL2 surface μ) (v : Plane)
        (a b : ℕ → PhaseL2 surface μ) (δ : ℕ → ℝ) (C : ℝ),
        Tendsto δ atTop (𝓝 0) →
        HasDerivAt (fun t : ℝ => koopman surface μ F t u) B 0 →
        (∀ᶠ n in atTop, 0 < δ n ∧ ‖b n‖ ≤ C * δ n ∧
          HasDerivAt (fun t : ℝ => koopman surface μ F t (a n)) (b n) 0 ∧
          (∀ᵐ q ∂μ.liouville,
            q ∉ {q | phaseProj surface q ∈ K ∧ L * δ n < coneClearance surface q} →
              a n q = 0)) →
        Tendsto (fun n => (δ n)⁻¹ • firstLinearPairing surface μ B
          (positionKernelAverage surface μ F (positionDerivativeWeight v) (-(δ n)) (a n)))
          atTop (𝓝 0) := by
  obtain ⟨L,ε,hL,hε,hbound⟩ := safeKernel_generator_pairing_bound surface μ F hsing K hK
  refine ⟨L,hL,?_⟩
  intro u B v a b δ C hδ hu hdata
  have hz := (positionDerivativeKernel_tendsto_zero surface μ F v u).comp hδ
  have hr : Tendsto (fun n => ‖positionKernelAverage surface μ F
      (positionDerivativeWeight v) (δ n) u‖ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,zero_mul] using hz.norm.mul
      (tendsto_const_nhds (x := C))
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [hdata,hδ.eventually (gt_mem_nhds hε)] with n hn hnε
  obtain ⟨hnpos,hnb,hder,hsupp⟩ := hn
  let R := ‖positionKernelAverage surface μ F (positionDerivativeWeight v) (δ n) u‖
  have h := hbound (δ n) hnpos hnε u B (a n) (b n) v hsupp hu hder
  have hnorm := h.trans (mul_le_mul_of_nonneg_left hnb (show 0 ≤ R from norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le)]
  apply (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hnpos.le)).trans_eq
  change (δ n)⁻¹ * (R * (C * δ n)) = R * C
  field_simp

#print axioms safeKernel_scaled_pairing_tendsto
#print axioms positionKernelAverage_inner
#print axioms safeKernel_generator_pairing_bound
end Q32.FlatSurface.FourierParallel
