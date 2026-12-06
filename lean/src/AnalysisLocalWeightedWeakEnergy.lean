import AnalysisLocalWeakCutoff
import AnalysisLocalWeakEnergy
import AnalysisLocalWeakBilinearEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Q32

/-- Combine finitely many local cutoffs using the polynomial a+b-ab. -/
private theorem combine_plane_cutoffs (Ω : Set ℂ) (a b : ℂ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b)
    (has : tsupport a ⊆ Ω) (hbs : tsupport b ⊆ Ω) :
    ContDiff ℝ ∞ (fun z => a z + b z - a z * b z) ∧
    HasCompactSupport (fun z => a z + b z - a z * b z) ∧
    tsupport (fun z => a z + b z - a z * b z) ⊆ Ω := by
  refine ⟨(ha.add hb).sub (ha.mul hb), ?_, ?_⟩
  · change HasCompactSupport ((a + b) - (a * b))
    exact (hac.add hbc).sub hac.mul_right
  · change tsupport ((a + b) - (a * b)) ⊆ Ω
    apply (tsupport_sub (a + b) (a * b)).trans
    apply union_subset
    · exact (tsupport_add a b).trans (union_subset has hbs)
    · exact tsupport_mul_subset_left.trans has

/-- A finite family of local cutoff plateaus can be joined without adding
any nonempty-index assumption. -/
private theorem finite_plane_cutoff (Ω : Set ℂ) {ι : Type*} (V : ι → Set ℂ)
    (b : ι → ℂ → ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hbc : ∀ i, HasCompactSupport (b i))
    (hbs : ∀ i, tsupport (b i) ⊆ Ω)
    (hbone : ∀ i z, z ∈ V i → b i z = 1)
    (t : Finset ι) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ ∀ z ∈ ⋃ i ∈ t, V i, χ z = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      refine ⟨(0 : ℂ → ℝ), contDiff_const, ?_, ?_, ?_⟩
      · exact HasCompactSupport.zero
      · simp
      · simp
  | @insert i t hit ih =>
      obtain ⟨a, ha, hac, has, haone⟩ := ih
      refine ⟨fun z => a z + b i z - a z * b i z,
        (combine_plane_cutoffs Ω a (b i) ha (hb i) hac (hbc i) has (hbs i)).1,
        (combine_plane_cutoffs Ω a (b i) ha (hb i) hac (hbc i) has (hbs i)).2.1,
        (combine_plane_cutoffs Ω a (b i) ha (hb i) hac (hbc i) has (hbs i)).2.2, ?_⟩
      intro z hz
      rcases mem_iUnion₂.mp hz with ⟨j, hj, hzj⟩
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        change a z + b i z - a z * b i z = 1
        rw [hbone i z hzj]
        ring
      · have hz' : z ∈ ⋃ k ∈ t, V k := mem_iUnion₂.mpr ⟨j, hj, hzj⟩
        change a z + b i z - a z * b i z = 1
        rw [haone z hz']
        ring

/-- A genuine compactly supported smooth cutoff, equal to 1 on an open
neighborhood of a given compact subset of an open plane set. -/
private theorem exists_plane_compact_interior_cutoff (Ω K : Set ℂ)
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (χ : ℂ → ℝ) (V : Set ℂ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧ ∀ z ∈ V, χ z = 1 := by
  classical
  choose b V hb hbc hbs hVo hxV hVΩ hbone using
    fun x : K => exists_planeOn_cutoff Ω hΩ x (hKΩ x.property)
  have hcover : K ⊆ ⋃ x : K, V x := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxV ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo hcover
  obtain ⟨χ, hχ, hχc, hχs, hχone⟩ := finite_plane_cutoff Ω V b hb hbc hbs hbone t
  refine ⟨χ, ⋃ x ∈ t, V x, hχ, hχc, hχs,
    isOpen_iUnion fun x => isOpen_iUnion fun _ => hVo x, ht, ?_, hχone⟩
  intro z hz
  obtain ⟨x, _, hzx⟩ := mem_iUnion₂.mp hz
  exact hVΩ x hzx

/-- Contract-specific form: the openness is extracted from the actual weak
on-derivative hypothesis, and the compact set is exactly tsupport φ. -/
private theorem exists_plane_test_interior_cutoff
    (Ω : Set ℂ) (f fx : ℂ → ℂ) (hx : HasPlaneWeakDerivOn Ω 1 f fx)
    (φ : ℂ → ℝ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    ∃ (χ : ℂ → ℝ) (V : Set ℂ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ω ∧ IsOpen V ∧ tsupport φ ⊆ V ∧ V ⊆ Ω ∧
      (∀ z ∈ V, χ z = 1) ∧ (∀ z ∈ V, fderiv ℝ χ z = 0) := by
  obtain ⟨χ, V, hχ, hχc, hχs, hV, hφV, hVΩ, hχone⟩ :=
    exists_plane_compact_interior_cutoff Ω (tsupport φ) hx.1 hφc hφs
  refine ⟨χ, V, hχ, hχc, hχs, hV, hφV, hVΩ, hχone, ?_⟩
  intro z hz
  have heq : χ =ᶠ[𝓝 z] (fun _ : ℂ => (1 : ℝ)) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact hχone w hw
  rw [heq.fderiv_eq]
  simp


/- Proofs of the two genuine L¹ clauses in C069.  All L² assumptions are
   on the restricted measure. No integrability or support of f outside Ω is used. -/
private theorem weighted_integrable_aux
    (Ω : Set ℂ) (f fx fy : ℂ → ℂ)
    (hf : MemLp f 2 ((volume : Measure ℂ).restrict Ω))
    (hfx : MemLp fx 2 ((volume : Measure ℂ).restrict Ω))
    (hfy : MemLp fy 2 ((volume : Measure ℂ).restrict Ω))
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun z : ℂ => star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)) Ω volume ∧
    IntegrableOn (fun z : ℂ => star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z)) Ω volume := by
  let μ : Measure ℂ := (volume : Measure ℂ).restrict Ω
  have hp : MemLp (planeWeakPartial fx fy) 2 μ := by
    change MemLp (fun z => (fx z - Complex.I * fy z) / 2) 2 μ
    simpa only [Pi.sub_apply, div_eq_mul_inv, mul_comm] using
      ((hfx.sub (hfy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹))
  have hq : MemLp (planeWeakPartialBar fx fy) 2 μ := by
    change MemLp (fun z => (fx z + Complex.I * fy z) / 2) 2 μ
    simpa only [Pi.add_apply, div_eq_mul_inv, mul_comm] using
      ((hfx.add (hfy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹))
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_top_of_hasCompactSupport hφc _
  have hdcont (v : ℂ) : Continuous (fun z => (fderiv ℝ φ z) v) :=
    ((hφ.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdtop (v : ℂ) : MemLp (fun z => (fderiv ℝ φ z) v) ⊤ μ :=
    (hdcont v).memLp_top_of_hasCompactSupport (hφc.fderiv_apply ℝ v) _
  have hd (v z : ℂ) : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) v =
      ((fderiv ℝ φ z) v : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z
      ((hφ.differentiable (by simp) z).hasFDerivAt)
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, ContinuousLinearMap.comp_apply] using
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv
  let dx : ℂ → ℂ := fun z => φ z • fx z + (fderiv ℝ φ z) 1 • f z
  let dy : ℂ → ℂ := fun z => φ z • fy z + (fderiv ℝ φ z) Complex.I • f z
  have hdx : MemLp dx 2 μ := (hfx.smul hφtop).add (hf.smul (hdtop 1))
  have hdy : MemLp dy 2 μ := (hfy.smul hφtop).add (hf.smul (hdtop Complex.I))
  have hdxp : MemLp (planeWeakPartial dx dy) 2 μ := by
    change MemLp (fun z => (dx z - Complex.I * dy z) / 2) 2 μ
    simpa only [Pi.sub_apply, div_eq_mul_inv, mul_comm] using
      ((hdx.sub (hdy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹))
  have hdxq : MemLp (planeWeakPartialBar dx dy) 2 μ := by
    change MemLp (fun z => (dx z + Complex.I * dy z) / 2) 2 μ
    simpa only [Pi.add_apply, div_eq_mul_inv, mul_comm] using
      ((hdx.add (hdy.const_mul Complex.I)).const_mul ((2 : ℂ)⁻¹))
  have hidentp (z : ℂ) : planeWeakPartial dx dy z =
      φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z := by
    simp only [planeWeakPartial, strongPartial, jetPartial, functionFlatJet, hd, dx, dy,
      Complex.real_smul]
    ring
  have hidentq (z : ℂ) : planeWeakPartialBar dx dy z =
      φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z := by
    simp only [planeWeakPartialBar, strongPartialBar, jetPartialBar, functionFlatJet, hd, dx, dy,
      Complex.real_smul]
    ring
  constructor
  · change Integrable (fun z => star (planeWeakPartial fx fy z) *
        (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)) μ
    have hi : Integrable (fun z => star (planeWeakPartial fx fy z) * planeWeakPartial dx dy z) μ :=
      hp.star.integrable_mul hdxp
    simpa only [hidentp] using hi
  · change Integrable (fun z => star (planeWeakPartialBar fx fy z) *
        (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z)) μ
    have hi : Integrable (fun z => star (planeWeakPartialBar fx fy z) * planeWeakPartialBar dx dy z) μ :=
      hq.star.integrable_mul hdxq
    simpa only [hidentq] using hi


private theorem lifted_fderiv (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (z v : ℂ) :
    (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) v = ((fderiv ℝ φ z) v : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z
    ((hφ.differentiable (by simp) z).hasFDerivAt)).fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h

private theorem cutoff_partial (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (f fx fy : ℂ → ℂ) (z : ℂ) :
    planeWeakPartial (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z =
      φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z := by
  simp only [planeWeakPartial, planeWeakCutoffDerivative, strongPartial, jetPartial,
    functionFlatJet, lifted_fderiv φ hφ, Complex.real_smul]
  ring

private theorem cutoff_partialBar (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (f fx fy : ℂ → ℂ) (z : ℂ) :
    planeWeakPartialBar (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z =
      φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z := by
  simp only [planeWeakPartialBar, planeWeakCutoffDerivative, strongPartialBar, jetPartialBar,
    functionFlatJet, lifted_fderiv φ hφ, Complex.real_smul]
  ring

private theorem cutoff_weighted_partial_eq (χ φ : ℂ → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hχflat : ∀ z ∈ tsupport φ, χ z = 1 ∧ fderiv ℝ χ z = 0)
    (f fx fy : ℂ → ℂ) (z : ℂ) :
    star (planeWeakPartial (planeWeakCutoffDerivative 1 χ f fx)
        (planeWeakCutoffDerivative Complex.I χ f fy) z) *
      planeWeakPartial (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z =
    star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z) := by
  rw [cutoff_partial φ hφ]
  by_cases hz : z ∈ tsupport φ
  · obtain ⟨hχz, hdχ⟩ := hχflat z hz
    congr 2
    simp [planeWeakPartial, planeWeakCutoffDerivative, hχz, hdχ]
  · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hdφ : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
    have hdφ1 : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) 1 = 0 := by
      rw [lifted_fderiv φ hφ, hdφ]; simp
    have hdφi : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) Complex.I = 0 := by
      rw [lifted_fderiv φ hφ, hdφ]; simp
    simp [hφz, strongPartial, jetPartial, functionFlatJet, hdφ1, hdφi]

private theorem cutoff_weighted_partialBar_eq (χ φ : ℂ → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hχflat : ∀ z ∈ tsupport φ, χ z = 1 ∧ fderiv ℝ χ z = 0)
    (f fx fy : ℂ → ℂ) (z : ℂ) :
    star (planeWeakPartialBar (planeWeakCutoffDerivative 1 χ f fx)
        (planeWeakCutoffDerivative Complex.I χ f fy) z) *
      planeWeakPartialBar (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z =
    star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z) := by
  rw [cutoff_partialBar φ hφ]
  by_cases hz : z ∈ tsupport φ
  · obtain ⟨hχz, hdχ⟩ := hχflat z hz
    congr 2
    simp [planeWeakPartialBar, planeWeakCutoffDerivative, hχz, hdχ]
  · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hdφ : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
    have hdφ1 : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) 1 = 0 := by
      rw [lifted_fderiv φ hφ, hdφ]; simp
    have hdφi : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) Complex.I = 0 := by
      rw [lifted_fderiv φ hφ, hdφ]; simp
    simp [hφz, strongPartialBar, jetPartialBar, functionFlatJet, hdφ1, hdφi]

private theorem weighted_zero_outside (Ω : Set ℂ) (φ : ℂ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ω)
    (f fx fy : ℂ → ℂ) (z : ℂ) (hz : z ∉ Ω) :
    star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z) = 0 ∧
    star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z) = 0 := by
  have hzs : z ∉ tsupport φ := fun h => hz (hφs h)
  have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hzs
  have hdφ : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hzs
  have hdφ1 : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) 1 = 0 := by
    rw [lifted_fderiv φ hφ, hdφ]; simp
  have hdφi : (fderiv ℝ (fun w : ℂ => (φ w : ℂ)) z) Complex.I = 0 := by
    rw [lifted_fderiv φ hφ, hdφ]; simp
  simp [hφz, strongPartial, strongPartialBar, jetPartial, jetPartialBar, functionFlatJet, hdφ1, hdφi]

private theorem restrict_weighted_bilinear (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (f fx fy : ℂ → ℂ) (φ χ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Ω)
    (hχflat : ∀ z ∈ tsupport φ, χ z = 1 ∧ fderiv ℝ χ z = 0)
    (hp : Integrable (fun z : ℂ =>
      star (planeWeakPartial (planeWeakCutoffDerivative 1 χ f fx)
        (planeWeakCutoffDerivative Complex.I χ f fy) z) *
      planeWeakPartial (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z) volume)
    (hb : Integrable (fun z : ℂ =>
      star (planeWeakPartialBar (planeWeakCutoffDerivative 1 χ f fx)
        (planeWeakCutoffDerivative Complex.I χ f fy) z) *
      planeWeakPartialBar (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z) volume)
    (he : (∫ z : ℂ,
      star (planeWeakPartial (planeWeakCutoffDerivative 1 χ f fx)
        (planeWeakCutoffDerivative Complex.I χ f fy) z) *
      planeWeakPartial (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z) =
      ∫ z : ℂ,
      star (planeWeakPartialBar (planeWeakCutoffDerivative 1 χ f fx)
        (planeWeakCutoffDerivative Complex.I χ f fy) z) *
      planeWeakPartialBar (planeWeakCutoffDerivative 1 φ f fx)
        (planeWeakCutoffDerivative Complex.I φ f fy) z) :
    IntegrableOn (fun z : ℂ => star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)) Ω volume ∧
    IntegrableOn (fun z : ℂ => star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z)) Ω volume ∧
    (∫ z in Ω, star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)) =
    ∫ z in Ω, star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z) := by
  let P : ℂ → ℂ := fun z => star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)
  let B : ℂ → ℂ := fun z => star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z)
  have hP : Integrable P volume := hp.congr (Filter.Eventually.of_forall
    (cutoff_weighted_partial_eq χ φ hφ hχflat f fx fy))
  have hB : Integrable B volume := hb.congr (Filter.Eventually.of_forall
    (cutoff_weighted_partialBar_eq χ φ hφ hχflat f fx fy))
  have heP : (∫ z : ℂ, P z) = ∫ z in Ω, P z := by
    rw [← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ω
    · simp [hz]
    · rw [Set.indicator_of_notMem hz]
      exact (weighted_zero_outside Ω φ hφ hφs f fx fy z hz).1
  have heB : (∫ z : ℂ, B z) = ∫ z in Ω, B z := by
    rw [← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ω
    · simp [hz]
    · rw [Set.indicator_of_notMem hz]
      exact (weighted_zero_outside Ω φ hφ hφs f fx fy z hz).2
  have he' : (∫ z : ℂ, P z) = ∫ z : ℂ, B z := by
    calc
      _ = (∫ z : ℂ, star (planeWeakPartial (planeWeakCutoffDerivative 1 χ f fx)
          (planeWeakCutoffDerivative Complex.I χ f fy) z) *
          planeWeakPartial (planeWeakCutoffDerivative 1 φ f fx)
          (planeWeakCutoffDerivative Complex.I φ f fy) z) := by
            apply integral_congr_ae
            filter_upwards with z
            exact (cutoff_weighted_partial_eq χ φ hφ hχflat f fx fy z).symm
      _ = (∫ z : ℂ, star (planeWeakPartialBar (planeWeakCutoffDerivative 1 χ f fx)
          (planeWeakCutoffDerivative Complex.I χ f fy) z) *
          planeWeakPartialBar (planeWeakCutoffDerivative 1 φ f fx)
          (planeWeakCutoffDerivative Complex.I φ f fy) z) := he
      _ = _ := by
            apply integral_congr_ae
            filter_upwards with z
            exact cutoff_weighted_partialBar_eq χ φ hφ hχflat f fx fy z
  exact ⟨hP.restrict, hB.restrict, heP.symm.trans (he'.trans heB)⟩
/-- The local weighted identity for weak Cartesian derivatives. -/
theorem weak_plane_wirtinger_weighted
    (Ω : Set ℂ) (f fx fy : ℂ → ℂ)
    (hf : MemLp f 2 ((volume : Measure ℂ).restrict Ω))
    (hfx : MemLp fx 2 ((volume : Measure ℂ).restrict Ω))
    (hfy : MemLp fy 2 ((volume : Measure ℂ).restrict Ω))
    (hx : HasPlaneWeakDerivOn Ω 1 f fx)
    (hy : HasPlaneWeakDerivOn Ω Complex.I f fy)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun z : ℂ => star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)) Ω volume ∧
    IntegrableOn (fun z : ℂ => star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z)) Ω volume ∧
    (∫ z in Ω, star (planeWeakPartial fx fy z) *
      (φ z • planeWeakPartial fx fy z + strongPartial (fun w : ℂ => (φ w : ℂ)) z * f z)) =
    ∫ z in Ω, star (planeWeakPartialBar fx fy z) *
      (φ z • planeWeakPartialBar fx fy z + strongPartialBar (fun w : ℂ => (φ w : ℂ)) z * f z) := by
  obtain ⟨χ, V, hχ, hχc, hχs, hV, hφV, hVΩ, hχone, hχd⟩ :=
    exists_plane_test_interior_cutoff Ω f fx hx φ hφc hφs
  have hflat : ∀ z ∈ tsupport φ, χ z = 1 ∧ fderiv ℝ χ z = 0 := by
    intro z hz
    exact ⟨hχone z (hφV hz), hχd z (hφV hz)⟩
  obtain ⟨hχf, hχfx⟩ := memLp_planeWeakCutoff Ω hx.1 1 χ f fx hχ hχc hχs hf hfx
  obtain ⟨_, hχfy⟩ := memLp_planeWeakCutoff Ω hx.1 Complex.I χ f fy hχ hχc hχs hf hfy
  obtain ⟨hφf, hφfx⟩ := memLp_planeWeakCutoff Ω hx.1 1 φ f fx hφ hφc hφs hf hfx
  obtain ⟨_, hφfy⟩ := memLp_planeWeakCutoff Ω hx.1 Complex.I φ f fy hφ hφc hφs hf hfy
  have hχfxw := hasPlaneWeakDerivOn_cutoff_global Ω 1 f fx χ hx hχ hχc hχs
  have hχfyw := hasPlaneWeakDerivOn_cutoff_global Ω Complex.I f fy χ hy hχ hχc hχs
  have hφfxw := hasPlaneWeakDerivOn_cutoff_global Ω 1 f fx φ hx hφ hφc hφs
  have hφfyw := hasPlaneWeakDerivOn_cutoff_global Ω Complex.I f fy φ hy hφ hφc hφs
  have hχcomp : HasCompactSupport (planeWeakCutoffValue χ f) :=
    (hasCompactSupport_planeWeakCutoff 1 χ f fx hχc).1
  have hφcomp : HasCompactSupport (planeWeakCutoffValue φ f) :=
    (hasCompactSupport_planeWeakCutoff 1 φ f fx hφc).1
  have hsχ : ∀ᵐ z ∂(volume : Measure ℂ),
      z ∉ tsupport (planeWeakCutoffValue χ f) → planeWeakCutoffValue χ f z = 0 :=
    Filter.Eventually.of_forall (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
  have hsφ : ∀ᵐ z ∂(volume : Measure ℂ),
      z ∉ tsupport (planeWeakCutoffValue φ f) → planeWeakCutoffValue φ f z = 0 :=
    Filter.Eventually.of_forall (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
  have hbi := weak_plane_wirtinger_bilinear (planeWeakCutoffValue χ f) (planeWeakCutoffValue φ f)
    (planeWeakCutoffDerivative 1 χ f fx) (planeWeakCutoffDerivative Complex.I χ f fy)
    (planeWeakCutoffDerivative 1 φ f fx) (planeWeakCutoffDerivative Complex.I φ f fy)
    hχf hφf hχfx hχfy hφfx hφfy hχfxw hχfyw hφfxw hφfyw
    (tsupport (planeWeakCutoffValue χ f)) (tsupport (planeWeakCutoffValue φ f))
    hχcomp hφcomp hsχ hsφ
  obtain ⟨hintp, hintb⟩ := weighted_integrable_aux Ω f fx fy hf hfx hfy φ hφ hφc
  refine ⟨hintp, hintb, ?_⟩
  exact (restrict_weighted_bilinear Ω hx.1 f fx fy φ χ hφ hφs hflat hbi.1 hbi.2.1 hbi.2.2).2.2

#print axioms weak_plane_wirtinger_weighted

end Q32
