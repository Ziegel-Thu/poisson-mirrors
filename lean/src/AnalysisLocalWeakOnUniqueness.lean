import AnalysisLocalWeakCharts
import AnalysisLimitsTestSeparation

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Topology

namespace Q32

/-- Only the compactly supported cutoff product is extended: the original
function is not asserted to have a global weak derivative. -/
noncomputable def planeOnCutoffProduct (Ω : Set ℂ) (χ : ℂ → ℝ) (u : ℂ → ℂ) : ℂ → ℂ :=
  Ω.indicator (fun z => χ z • u z)

/-- Boundedness of a compactly supported continuous cutoff makes the product
L² on the actual restricted measure; the indicator then gives global L². -/
theorem memLp_planeOnCutoffProduct (Ω : Set ℂ) (hΩ : IsOpen Ω) (χ : ℂ → ℝ)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (u : ℂ → ℂ)
    (hu : MemLp u 2 ((volume : Measure ℂ).restrict Ω)) :
    MemLp (planeOnCutoffProduct Ω χ u) 2 (volume : Measure ℂ) := by
  unfold planeOnCutoffProduct
  apply (memLp_indicator_iff_restrict hΩ.measurableSet).2
  have hχtop : MemLp χ (⊤ : ENNReal) ((volume : Measure ℂ).restrict Ω) :=
    hχ.memLp_top_of_hasCompactSupport hχc _
  exact hu.smul hχtop

/-- The indicator does not alter the product when the cutoff is supported
inside Ω, including on the boundary and outside Ω. -/
theorem planeOnCutoffProduct_eq (Ω : Set ℂ) (χ : ℂ → ℝ) (u : ℂ → ℂ)
    (hχs : tsupport χ ⊆ Ω) :
    planeOnCutoffProduct Ω χ u = fun z => χ z • u z := by
  funext z
  by_cases hz : z ∈ Ω
  · simp [planeOnCutoffProduct, hz]
  · have hzχ : z ∉ tsupport χ := fun h => hz (hχs h)
    simp [planeOnCutoffProduct, hz, image_eq_zero_of_notMem_tsupport hzχ]

/-- Multiplying an arbitrary global test by an interior cutoff produces a
genuine smooth compactly supported Ω-test. -/
theorem planeOn_cutoff_test (Ω : Set ℂ) (χ φ : ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ω) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z => χ z * φ z) ∧
    HasCompactSupport (fun z => χ z * φ z) ∧
    tsupport (fun z => χ z * φ z) ⊆ Ω := by
  refine ⟨hχ.mul hφ, hχc.mul_right, ?_⟩
  exact tsupport_mul_subset_left.trans hχs

/-- The explicit support bridge for testing the localized product. -/
theorem planeOn_cutoff_test_indicator (Ω : Set ℂ) (χ φ : ℂ → ℝ) (u : ℂ → ℂ) :
    (fun z => φ z • planeOnCutoffProduct Ω χ u z) =
      Ω.indicator (fun z => (χ z * φ z) • u z) := by
  funext z
  by_cases hz : z ∈ Ω
  · simp only [planeOnCutoffProduct, indicator_of_mem hz]
    rw [smul_smul, mul_comm (φ z)]
  · simp [planeOnCutoffProduct, hz]

theorem planeOn_cutoff_test_integral (Ω : Set ℂ) (hΩ : IsOpen Ω) (χ φ : ℂ → ℝ)
    (u : ℂ → ℂ) :
    (∫ z : ℂ, φ z • planeOnCutoffProduct Ω χ u z) =
      ∫ z in Ω, (χ z * φ z) • u z := by
  rw [planeOn_cutoff_test_indicator, integral_indicator hΩ.measurableSet]

/-- Both integrals in the support bridge are genuinely integrable, by
Hölder applied to the compactly supported test and the localized L² source. -/
theorem integrable_planeOn_cutoff_test (Ω : Set ℂ) (hΩ : IsOpen Ω) (χ φ : ℂ → ℝ)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (u : ℂ → ℂ)
    (hu : MemLp u 2 ((volume : Measure ℂ).restrict Ω)) :
    Integrable (fun z => φ z • planeOnCutoffProduct Ω χ u z) (volume : Measure ℂ) ∧
    Integrable (fun z => (χ z * φ z) • u z) ((volume : Measure ℂ).restrict Ω) := by
  have hh := memLp_planeOnCutoffProduct Ω hΩ χ hχ hχc u hu
  have hp : MemLp φ 2 (volume : Measure ℂ) := hφ.memLp_of_hasCompactSupport hφc
  have hmul : MemLp (φ • planeOnCutoffProduct Ω χ u) 1 (volume : Measure ℂ) := hh.smul hp
  have hi : Integrable (fun z => φ z • planeOnCutoffProduct Ω χ u z) (volume : Measure ℂ) :=
    memLp_one_iff_integrable.mp hmul
  refine ⟨hi, ?_⟩
  rw [planeOn_cutoff_test_indicator] at hi
  exact (integrable_indicator_iff hΩ.measurableSet).mp hi

/-- The global separation theorem is applied only after the interior cutoff
has converted every global test into a legal Ω-test. -/
theorem planeOnCutoffProduct_ae_zero (Ω : Set ℂ) (hΩ : IsOpen Ω) (u : ℂ → ℂ)
    (hu : MemLp u 2 ((volume : Measure ℂ).restrict Ω))
    (ht : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z in Ω, φ z • u z) = 0)
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ω) :
    planeOnCutoffProduct Ω χ u =ᵐ[(volume : Measure ℂ)] 0 := by
  apply ae_eq_zero_of_plane_test_integrals _
    (memLp_planeOnCutoffProduct Ω hΩ χ hχ.continuous hχc u hu)
  intro φ hφ hφc
  have hprod := planeOn_cutoff_test Ω χ φ hχ hχc hχs hφ
  have _hintegrable := integrable_planeOn_cutoff_test Ω hΩ χ φ hχ.continuous hχc
    hφ.continuous hφc u hu
  rw [planeOn_cutoff_test_integral Ω hΩ χ φ u]
  exact ht _ hprod.1 hprod.2.1 hprod.2.2

/-- Every point of Ω admits a genuine C∞ bump equal to one in an open
neighborhood and whose closed support is strictly inside Ω. -/
theorem exists_planeOn_cutoff (Ω : Set ℂ) (hΩ : IsOpen Ω) (x : ℂ) (hx : x ∈ Ω) :
    ∃ (χ : ℂ → ℝ) (V : Set ℂ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∀ z ∈ V, χ z = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨b, Metric.ball x (r/4), b.contDiff, b.hasCompactSupport, ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro z hz
    apply hball
    apply Metric.mem_ball.mpr
    have hz' : dist z x ≤ r / 2 := Metric.mem_closedBall.mp hz
    linarith
  · intro z hz
    apply hball
    have hz' : dist z x < r / 4 := Metric.mem_ball.mp hz
    exact Metric.mem_ball.mpr (by linarith)
  · intro z hz
    apply b.one_of_mem_closedBall
    apply Metric.mem_closedBall.mpr
    exact le_of_lt (Metric.mem_ball.mp hz)

/-- A countable subcover of the open neighborhoods transfers the localized
a.e. zero statements back to the whole restricted domain, even when Ω is empty. -/
theorem ae_zero_of_planeOn_cutoffs (Ω : Set ℂ) (hΩ : IsOpen Ω) (u : ℂ → ℂ)
    (hχ : ∀ χ : ℂ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
       (fun z => χ z • u z) =ᵐ[(volume : Measure ℂ).restrict Ω] 0) :
    u =ᵐ[(volume : Measure ℂ).restrict Ω] 0 := by
  classical
  choose χ V hχsmooth hχcompact hχsub hVopen hxV hVsub hVone using
    fun x : Ω => exists_planeOn_cutoff Ω hΩ x x.property
  obtain ⟨t, htcount, htcover⟩ := isOpen_iUnion_countable V hVopen
  have hΩcover : Ω ⊆ ⋃ x ∈ t, V x := by
    rw [htcover]
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxV ⟨z, hz⟩⟩
  have hae : ∀ᵐ z ∂(volume : Measure ℂ).restrict (⋃ x ∈ t, V x), u z = 0 := by
    apply (ae_restrict_biUnion_iff V htcount _).2
    intro x hx
    have hzero := ae_mono (Measure.restrict_mono (hVsub x) le_rfl)
      (hχ (χ x) (hχsmooth x) (hχcompact x) (hχsub x))
    filter_upwards [hzero, self_mem_ae_restrict (hVopen x).measurableSet] with z hz hzV
    simpa [hVone x z hzV] using hz
  exact ae_mono (Measure.restrict_mono hΩcover le_rfl) hae

/-- Real smooth compactly supported tests lying inside an open plane domain
separate complex L² functions on its restricted volume. -/
theorem ae_eq_zero_of_planeOn_test_integrals (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (u : ℂ → ℂ) (hu : MemLp u 2 ((volume : Measure ℂ).restrict Ω))
    (ht : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z in Ω, φ z • u z) = 0) :
    u =ᵐ[(volume : Measure ℂ).restrict Ω] 0 := by
  apply ae_zero_of_planeOn_cutoffs Ω hΩ u
  intro χ hχ hχc hχs
  have hzero := planeOnCutoffProduct_ae_zero Ω hΩ u hu ht χ hχ hχc hχs
  rw [planeOnCutoffProduct_eq Ω χ u hχs] at hzero
  exact ae_restrict_of_ae hzero

/-- The given weak derivatives are unique on Ω; no derivative existence or
global boundary regularity is asserted. -/
theorem hasPlaneWeakDerivOn_unique_ae (Ω : Set ℂ) (v : ℂ) (f g₁ g₂ : ℂ → ℂ)
    (hg₁ : MemLp g₁ 2 ((volume : Measure ℂ).restrict Ω))
    (hg₂ : MemLp g₂ 2 ((volume : Measure ℂ).restrict Ω))
    (h₁ : HasPlaneWeakDerivOn Ω v f g₁) (h₂ : HasPlaneWeakDerivOn Ω v f g₂) :
    g₁ =ᵐ[(volume : Measure ℂ).restrict Ω] g₂ := by
  have hz := ae_eq_zero_of_planeOn_test_integrals Ω h₁.1 (fun z => g₁ z - g₂ z)
    (hg₁.sub hg₂) (by
    intro φ hφ hc hs
    have hi₁ := integrable_planeOn_test_smul Ω g₁ h₁.2.2.1 φ hφ.continuous hc hs
    have hi₂ := integrable_planeOn_test_smul Ω g₂ h₂.2.2.1 φ hφ.continuous hc hs
    simp_rw [smul_sub, integral_sub hi₁ hi₂]
    have ha := h₁.2.2.2 φ hφ hc hs
    have hb := h₂.2.2.2 φ hφ hc hs
    have heq : (∫ z in Ω, φ z • g₁ z) = ∫ z in Ω, φ z • g₂ z := by
      exact neg_injective (ha.symm.trans hb)
    exact sub_eq_zero.mpr heq)
  filter_upwards [hz] with z hz
  exact sub_eq_zero.mp hz

end Q32

#print axioms Q32.memLp_planeOnCutoffProduct
#print axioms Q32.planeOnCutoffProduct_eq
#print axioms Q32.planeOn_cutoff_test
#print axioms Q32.planeOn_cutoff_test_integral
#print axioms Q32.integrable_planeOn_cutoff_test
#print axioms Q32.planeOnCutoffProduct_ae_zero
#print axioms Q32.exists_planeOn_cutoff
#print axioms Q32.ae_zero_of_planeOn_cutoffs
#print axioms Q32.ae_eq_zero_of_planeOn_test_integrals
#print axioms Q32.hasPlaneWeakDerivOn_unique_ae
