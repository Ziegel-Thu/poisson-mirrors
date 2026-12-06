import Q32ScaleAssembly
import FourierParallelGoodAverage

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_smoothed_weak_comparison (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (a : ℕ → PhaseL2 surface μ)
    (M : ℝ) (hM : ∀ n, ‖a n‖ ≤ M) (w : PhaseL2 surface μ) :
    Tendsto (fun n => inner ℂ w (positionSmoothing surface μ F (δ n) (a n) - a n)) atTop (𝓝 0) := by
  have h (n : ℕ) : inner ℂ w (positionSmoothing surface μ F (δ n) (a n) - a n) =
      inner ℂ (positionSmoothing surface μ F (-(δ n)) w - w) (a n) := by
    rw [inner_sub_right,inner_sub_left]
    congr 1
    unfold positionSmoothing
    rw [neg_neg]
    simpa only [neg_neg] using positionKernelAverage_inner surface μ F planeKernel planeKernel_integrable (-(δ n)) (a n) w
  have hs := (positionSmoothing_tendsto surface μ F w).comp (by
    simpa only [neg_zero] using hδ.neg)
  have hn : Tendsto (fun n => ‖positionSmoothing surface μ F (-(δ n)) w - w‖ * M)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,zero_mul] using
      (hs.sub (tendsto_const_nhds (x := w))).norm.mul (tendsto_const_nhds (x := M))
  apply squeeze_zero_norm' _ hn
  exact Eventually.of_forall fun n => by
    rw [h]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))

private theorem q32_goodAverage_data (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hsing : sing.Nonempty) (L : ℝ) (hL : 0 ≤ L)
    (a : PhaseL2 surface μ) (ha : FlowInvariant F a)
    (H : ℝ) (hH : 0 ≤ H) (hh : ∀ᵐ z ∂μ.liouville, ‖a z‖ ≤ H)
    (K : Set X) (hK : IsCompact K) (hka : ∀ᵐ z ∂μ.liouville, phaseProj surface z ∉ K → a z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 < s → 0 < δ →
      (∀ p : {x : X // x ∈ sing}, (L+1)*δ < (surface.cone p).radius) →
      ∃ g b : PhaseL2 surface μ,
        ‖g‖ ≤ ‖a‖ ∧ ‖g-a‖ ≤ H * Real.sqrt (2*C*(s+δ^2)) ∧
        (∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H) ∧
        (∀ᵐ z ∂μ.liouville, z ∉ {z | phaseProj surface z ∈ K ∧ L*δ < coneClearance surface z} →
          g z = 0) ∧
        HasDerivAt (fun t : ℝ => koopman surface μ F t g) b 0 ∧
        ‖b‖ ≤ 2*‖a‖*δ/s := by
  obtain ⟨C,hC,h⟩ := regularFlow_good_average surface μ F hsing L hL a ha H hH hh K hK hka
  refine ⟨C,hC,?_⟩
  intro s δ hs hδ hcone
  obtain ⟨hT,_,_,hg,hclose,hheight,_,_,hsupp,hdom,heq,_,hb,_⟩ := h s δ hs hδ hcone
  refine ⟨_,_,hg,hclose,?_,hsupp,?_,hb⟩
  · filter_upwards [hheight,hh] with z h1 h2
    exact h1.trans h2
  · rw [heq]
    exact regularFlow_timeAverage_hasDerivAt surface μ F (s/δ) hT _

private theorem q32_nonempty_cover_and_clearance (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (hsing : sing.Nonempty) (K : Set X) (hK : IsCompact K) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ∀ Q : ℝ, L ≤ Q → ∀ δ : ℝ, 0 < δ → δ < ε →
    ∀ a : PhaseL2 surface μ,
      (∀ᵐ z ∂μ.liouville, z ∉ {z | phaseProj surface z ∈ K ∧ Q*δ < coneClearance surface z} →
        a z = 0) → Q32SafeSmoothingCover surface μ δ a := by
  letI : ProperSpace X := surface.proper
  obtain ⟨r,hr,hKr⟩ := hK.exists_isCompact_cthickening
  obtain ⟨A,ε,hA,hε,hcov⟩ := compact_auxDisk_safeCover surface hsing _ hKr
  refine ⟨A+3,min ε (r/3),by positivity,lt_min hε (by positivity),?_⟩
  intro Q hQ δ hδ hδε a ha
  let R := K ∩ {p : X | Q*δ ≤ Metric.infDist p (↑sing : Set X)}
  have hR : IsCompact R := hK.inter_right
    (isClosed_le continuous_const (Metric.lipschitz_infDist_pt _).continuous)
  refine ⟨R,hR,?_,?_⟩
  · filter_upwards [ha] with z hz hnot
    apply hz
    rintro ⟨hk,hc⟩
    exact hnot ⟨hk,hc.le⟩
  · intro p hp
    have hRsub : R ⊆ K := inter_subset_left
    have hK' : p.val ∈ Metric.cthickening r K :=
      (Metric.cthickening_mono (by linarith [hδε.trans_le (min_le_right _ _)]) K)
        (Metric.cthickening_subset_of_subset _ hRsub hp)
    have hclr : A*δ < Metric.infDist p.val (↑sing : Set X) := by
      have hc2 : Metric.cthickening (2*δ) R ⊆ Metric.thickening ( (5/2:ℝ)*δ) R :=
        Metric.cthickening_subset_thickening' (by positivity) (by linarith) _
      obtain ⟨u,hu,hd⟩ := Metric.mem_thickening_iff.mp (hc2 hp)
      have hdiff := (Metric.lipschitz_infDist_pt (↑sing : Set X)).dist_le_mul u p.val
      simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hdiff
      have hbound := (le_abs_self _).trans hdiff
      have hur : Q*δ ≤ Metric.infDist u (↑sing : Set X) := hu.2
      have hh := mul_le_mul_of_nonneg_right hQ hδ.le
      rw [dist_comm] at hd
      linarith
    exact hcov p hK' δ hδ (hδε.trans_le (min_le_left _ _)) hclr

theorem q32_prepareScaleCore_nonempty (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (hsing : sing.Nonempty) (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) :
    Q32PrepareScaleCoreLeaf surface μ F a E K H := by
  intro hK hH hinv hsup hh he
  obtain ⟨u,hu⟩ := he
  obtain ⟨L₁,ε₁,hL₁,hε₁,hkernel⟩ := safeKernel_hasDerivAt surface μ F hsing K hK
  obtain ⟨L₂,hL₂,hpair⟩ := safeKernel_scaled_pairing_tendsto surface μ F hsing K hK
  obtain ⟨L₃,ε₃,hL₃,hε₃,hcov⟩ := q32_nonempty_cover_and_clearance surface μ hsing K hK
  let L := max (max L₁ L₂) L₃
  have h₁ : L₁ ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : L₂ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : L₃ ≤ L := le_max_right _ _
  have hL : 0 ≤ L := hL₁.le.trans h₁
  obtain ⟨C₀,hC₀,havg⟩ := q32_goodAverage_data surface μ F hsing L hL a hinv H hH hh K hK hsup
  let M := ∫ q : Plane, |positionDerivativeWeight Complex.I q|
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let D := Real.sqrt (2 * M * ‖a‖^2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let C := max (H * Real.sqrt (2*C₀)) D
  have hC : 0 ≤ C := hD.trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro s hs
  obtain ⟨ε,hε,hεgood⟩ := Metric.eventually_nhds_iff.mp
    (coneClearance_radius_eventually_admissible surface L)
  let c := (min (min ε₁ ε₃) ε) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ (n : ℕ) : ℝ := c / ((n:ℝ)+1)
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  have hδc (n) : δ n ≤ c := div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδall (n) : δ n < min (min ε₁ ε₃) ε := (hδc n).trans_lt (by
    dsimp [c]; exact half_lt_self (lt_min (lt_min hε₁ hε₃) hε))
  have hδ₁ (n) : δ n < ε₁ := (hδall n).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₃ (n) : δ n < ε₃ := (hδall n).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδz : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)+1))
        atTop (𝓝 0)).const_mul c
  have hadd (n) : ∀ p : {x : X // x ∈ sing}, (L+1)*δ n < (surface.cone p).radius := by
    apply hεgood
    simpa only [Real.dist_eq,sub_zero,abs_of_pos (hδ n)] using (hδall n).trans_le (min_le_right _ _)
  choose g b hgn hclose hheight hsup' hgraph hbn using fun n => havg s (δ n) hs (hδ n) (hadd n)
  let Dsup (Q d : ℝ) := {z : RegularPhase surface | phaseProj surface z ∈ K ∧ Q*d < coneClearance surface z}
  have hsup_le (Q : ℝ) (hQ : Q ≤ L) (n : ℕ) :
      ∀ᵐ z ∂μ.liouville, z ∉ Dsup Q (δ n) → g n z = 0 := by
    filter_upwards [hsup' n] with z hz hn
    exact hz (fun ⟨hk,hclr⟩ => hn ⟨hk,
      (mul_le_mul_of_nonneg_right hQ (hδ n).le).trans_lt hclr⟩)
  let v (n : ℕ) := positionSmoothing surface μ F (δ n) (b n)
  have hv (n) : ‖v n‖ ≤ 2*‖a‖*δ n/s :=
    (positionSmoothing_norm_le surface μ F _ _).trans (hbn n)
  refine ⟨{
    δ := δ, raw := g, speed := v, δpos := hδ, δzero := hδz, raw_bdd := hgn
    raw_close := ?_, raw_support := ?_, raw_height := hheight
    safe := fun n => hcov L h₃ _ (hδ n) (hδ₃ n) _ (hsup' n)
    smooth_compare := q32_smoothed_weak_comparison surface μ F δ hδz g ‖a‖ hgn
    smooth_graph := ?_, speed_zero := ?_, energy_product := ?_, pair_zero := ?_ }⟩
  · intro n
    have hn := hclose n
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*C₀),← mul_assoc] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro n
    filter_upwards [hsup' n] with z hz hn
    exact hz (fun h => hn h.1)
  · intro n
    exact hkernel _ (hδ n) (hδ₁ n) planeKernel planeKernel_integrable planeKernel_unitSupport
      _ _ (hsup_le L₁ h₁ n) (hgraph n)
  · apply squeeze_zero_norm' (Eventually.of_forall hv)
    simpa only [mul_zero,zero_div] using ((hδz.const_mul (2*‖a‖)).div_const s)
  · intro n
    have hY : ‖q32TransverseSmooth surface μ F (δ n) (g n)‖ ≤ (δ n)⁻¹ * (M * ‖a‖) := by
      rw [q32TransverseSmooth,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hδ n).le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hδ n).le)
      exact (positionKernelAverage_norm_le surface μ F _ (positionDerivativeWeight_integrable Complex.I)
        _ _).trans (mul_le_mul_of_nonneg_left (hgn n) hM)
    apply (mul_le_mul (hv n) hY (norm_nonneg _) (by positivity)).trans
    have heq : (2*‖a‖*δ n/s) * ((δ n)⁻¹*(M*‖a‖)) = D^2/s := by
      rw [show D^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 2*M*‖a‖^2)]
      field_simp [(hδ n).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hD (le_max_right _ _) 2) hs.le
  · have hbnd (n) : ‖b n‖ ≤ (2*‖a‖/s) * δ n := by
      simpa only [div_mul_eq_mul_div] using hbn n
    have ht := hpair u E Complex.I g b δ (2*‖a‖/s) hδz hu
      (Eventually.of_forall fun n => ⟨hδ n,hbnd n,hgraph n,hsup_le L₂ h₂ n⟩)
    simpa only [q32TransverseSmooth,firstLinearPairing,inner_smul_left_eq_smul] using ht

#print axioms q32_smoothed_weak_comparison
#print axioms q32_prepareScaleCore_nonempty
end Q32.FlatSurface.FourierParallel
