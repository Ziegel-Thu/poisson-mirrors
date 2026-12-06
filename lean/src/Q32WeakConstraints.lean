import Q32FirstWeakSubsequence
import Q32WeakTransportIdentification
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Q32.FlatSurface.FourierParallel

theorem q32_innerWeak_mem_closedConvex {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Set V) (hC : Convex ℝ S) (hS : IsClosed S) (x : ℕ → V) (g : V)
    (hx : ∀ n, x n ∈ S) (hg : q32InnerWeak x g) : g ∈ S := by
  by_contra h
  obtain ⟨f,R,hR,hgR⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hC hS h
  let w := (InnerProductSpace.toDual ℂ V).symm f
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (hg w)
  simp only [w, Function.comp_apply, InnerProductSpace.toDual_symm_apply] at ht
  change R < (f g).re at hgR
  have hn : ∀ᶠ n in atTop, (f (x n)).re ≤ R :=
    Eventually.of_forall fun n => (hR (x n) (hx n)).le
  exact not_le_of_gt hgR (le_of_tendsto ht hn)

variable {α : Type*} [MeasurableSpace α]

theorem q32_isClosed_ae_bound (μ : Measure α) (H : ℝ) :
    IsClosed {v : Lp ℂ 2 μ | ∀ᵐ x ∂μ, ‖v x‖ ≤ H} := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  have hf' : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ H := hf
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  change ∀ᵐ x ∂μ, ‖g x‖ ≤ H
  filter_upwards [ae_all_iff.mpr hf',hk] with x hx hlim
  exact le_of_tendsto hlim.norm (Eventually.of_forall fun n => hx (k n))

private theorem scalar_convex_norm_le (a b H : ℝ) (z w : ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hz : ‖z‖ ≤ H) (hw : ‖w‖ ≤ H) :
    ‖a • z + b • w‖ ≤ H := by
  calc
    _ ≤ ‖a • z‖ + ‖b • w‖ := norm_add_le _ _
    _ ≤ a * H + b * H := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hw hb)
    _ = H := by rw [← add_mul,hab,one_mul]

private theorem lp_real_convex_coe (μ : Measure α) (a b : ℝ) (u v : Lp ℂ 2 μ) :
    ((a • u + b • v : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x => a • u x + b • v x := by
  filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,Lp.coeFn_smul b v]
    with x hadd hua hvb
  exact hadd.trans (congrArg₂ (· + ·) hua hvb)

theorem q32_convex_ae_bound (μ : Measure α) (H : ℝ) :
    Convex ℝ {v : Lp ℂ 2 μ | ∀ᵐ x ∂μ, ‖v x‖ ≤ H} := by
  intro u hu v hv a b ha hb hab
  have hu' : ∀ᵐ x ∂μ, ‖u x‖ ≤ H := hu
  have hv' : ∀ᵐ x ∂μ, ‖v x‖ ≤ H := hv
  change ∀ᵐ x ∂μ, ‖(a • u + b • v : Lp ℂ 2 μ) x‖ ≤ H
  have hbnd : ∀ᵐ x ∂μ, ‖a • u x + b • v x‖ ≤ H :=
    hu'.mp (hv'.mono (fun x hx hy => scalar_convex_norm_le a b H (u x) (v x) ha hb hab hy hx))
  exact (lp_real_convex_coe μ a b u v).mp (hbnd.mono (fun x hx he => (congrArg norm he).le.trans hx))

theorem q32_isClosed_supportedL2 (μ : Measure α) (S : Set α) :
    IsClosed (supportedL2 μ S : Set (Lp ℂ 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  have hf' : ∀ n, ∀ᵐ x ∂μ, x ∉ S → f n x = 0 := hf
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  change ∀ᵐ x ∂μ, x ∉ S → g x = 0
  filter_upwards [ae_all_iff.mpr hf',hk] with x hx hlim hxS
  have hzero : ∀ n, f (k n) x = 0 := fun n => hx (k n) hxS
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using
    (tendsto_const_nhds (x := (0 : ℂ)) : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The remaining distributional identification is exclusively the two
coefficient derivatives; support, height and local transport are proved. -/
def Q32WeakFourierIdentificationLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) : Prop :=
  ∀ (u : ℕ → PhaseL2 surface μ) (P B : ℕ → ℤ → PhaseL2 surface μ)
    (g : PhaseL2 surface μ) (Pg Bg : ℤ → PhaseL2 surface μ),
    (∀ n, HasFourierWeakDerivatives surface μ (u n) (P n) (B n)) →
    q32InnerWeak u g →
    (∀ j, q32InnerWeak (fun n => P n j) (Pg j)) →
    (∀ j, q32InnerWeak (fun n => B n j) (Bg j)) →
    HasFourierWeakDerivatives surface μ g Pg Bg

theorem q32_firstWeakIdentification_of_FourierLeaf (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (F : RegularGeodesicFlow surface μ)
    (a E : PhaseL2 surface μ) (K : Set X) (H : ℝ) (m : ℤ)
    (hf : Q32WeakFourierIdentificationLeaf surface μ) :
    Q32FirstWeakIdentificationLeaf surface μ F a E K H m := by
  intro C s S k hk g P B hraw hsm hP hB
  have hheight : ∀ᵐ z ∂μ.liouville, ‖g z‖ ≤ H :=
    q32_innerWeak_mem_closedConvex _ (q32_convex_ae_bound _ _) (q32_isClosed_ae_bound _ _)
      _ _ (fun n => S.raw_height (k n)) hraw
  let D := phaseProj surface ⁻¹' K
  have hK : g ∈ supportedL2 μ.liouville D :=
    q32_innerWeak_mem_closedConvex _ ((supportedL2 μ.liouville D).restrictScalars ℝ).convex
      (q32_isClosed_supportedL2 _ _) _ _ (fun n => S.raw_support (k n)) hraw
  exact ⟨hheight,hK,
    q32_localTransport_zero_of_weak surface μ F _ _ g hsm (S.speed_zero.comp hk.tendsto_atTop)
      (fun n => S.smooth_graph (k n)),
    hf (S.smooth ∘ k) (S.P ∘ k) (S.B' ∘ k) g P B
      (fun n => S.weakD (k n)) hsm hP hB⟩

#print axioms q32_innerWeak_mem_closedConvex
#print axioms q32_isClosed_ae_bound
#print axioms q32_convex_ae_bound
#print axioms q32_isClosed_supportedL2
#print axioms q32_firstWeakIdentification_of_FourierLeaf
end Q32.FlatSurface.FourierParallel
