import Q32AuxSmoothWeakTests

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_atlasAxis_test_of_aux_germ (surface : EuclideanConeSurface X sing)
    (a b : RegularPhase surface → ℂ) (ξ : Plane) (c : AuxFlatChart (RegularPart X sing))
    (e : DirectionChart (RegularPart X sing)) (U : Set Plane) (hU : IsOpen U)
    (hUs : U ⊆ (c.val.symm.trans e.val).source)
    (A : OrientedRigidMotion) (hA : EqOn (c.val.symm.trans e.val) A.apply U)
    (good : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ ψ : Direction → ℂ, Continuous ψ → q32AuxAxisTest surface.regularFlat a b ξ c φ ψ)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ A.apply '' U) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    q32AtlasAxisTest surface.regularFlat a b ξ e φ ψ := by
  let φ₀ := φ ∘ A.apply
  let ψ₀ (θ : Direction) := ψ (θ + A.angle)
  have hφ₀ : ContDiff ℝ ∞ φ₀ := hφ.comp (orientedRigid_contDiff A)
  have hφ₀c : HasCompactSupport φ₀ := hφc.comp_homeomorph A.toIsometryEquiv.toHomeomorph
  have hφ₀s : tsupport φ₀ ⊆ U := by
    intro z hz
    have hh := tsupport_comp_subset_preimage (f := A.apply) φ A.isometry.continuous hz
    obtain ⟨y,hy,he⟩ := hφs hh
    exact (A.isometry.injective he) ▸ hy
  have hψ₀ : Continuous ψ₀ := hψ.comp (continuous_id.add continuous_const)
  have h := (q32_auxAxis_germ_test_iff surface a b ξ c e U hU hUs A hA φ₀ hφ₀ hφ₀s ψ₀).mp
    (good φ₀ hφ₀ hφ₀c hφ₀s ψ₀ hψ₀)
  have hE : φ₀ ∘ A.symm.apply = φ := by funext z; simp [φ₀,Function.comp_def]
  have hP : (fun θ => ψ₀ (θ-A.angle)) = ψ := by funext θ; simp [ψ₀]
  rwa [hE,hP] at h

/-- Actual distributional locality in one chart, checked by finite
partition of the position test and linearity of the integrals. -/
theorem q32_axisOn_of_atlas_germs (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a b : PhaseL2 surface μ)
    (ξ : Plane) (D : Set (RegularPart X sing))
    (h : ∀ e : DirectionChart (RegularPart X sing), ∀ x ∈ e.val.target,
      e.val.symm x ∈ D →
      ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ V ⊆ e.val.target ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          ∀ ψ : Direction → ℂ, Continuous ψ →
            q32AtlasAxisTest surface.regularFlat a b ξ e φ ψ) :
    HasLocalAxisOn surface a b ξ D := by
  intro e φ hφ hφc hφs hφD ψ hψ
  let K := tsupport φ
  have hU (z : K) := h e z.val (hφs z.property) (hφD z.property)
  choose U hUo hUz hUs hUa using hU
  obtain ⟨N,id,f,hf,hs⟩ := q32_plane_test_partition U hUo φ hφ hφc
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hUz ⟨x,hx⟩⟩)
  let ν := ((volume : Measure Plane).restrict e.val.target).prod angleHaar
  let L (i : Fin N) (z : Plane × Direction) := fderiv ℝ (f i) z.1 (directionVector z.2 * ξ) •
    (ψ z.2 * chartPull surface.regularFlat a e z)
  let R (i : Fin N) (z : Plane × Direction) := f i z.1 • (ψ z.2 * chartPull surface.regularFlat b e z)
  have hi (i : Fin N) := q32_axis_test_integrable surface μ e a b ξ (f i)
    (hf i).1 (hf i).2.1 ((hf i).2.2.trans (inter_subset_left.trans hφs)) ψ hψ
  have hg (i : Fin N) : (∫ z, L i z ∂ν) = -(∫ z, R i z ∂ν) :=
    hUa (id i) (f i) (hf i).1 (hf i).2.1 ((hf i).2.2.trans inter_subset_right) ψ hψ
  have hA (z : Plane × Direction) :
      fderiv ℝ φ z.1 (directionVector z.2*ξ) • (ψ z.2 * chartPull surface.regularFlat a e z) =
        ∑ i, L i z := by
    rw [show φ = fun x => ∑ i, f i x from funext hs,
      fderiv_fun_sum (fun i _ => (hf i).1.differentiable (by simp) z.1),sum_apply,Finset.sum_smul]
  have hB (z : Plane × Direction) :
      φ z.1 • (ψ z.2 * chartPull surface.regularFlat b e z) = ∑ i, R i z := by
    rw [hs z.1,Finset.sum_smul]
  change (∫ z : Plane × Direction, fderiv ℝ φ z.1 (directionVector z.2*ξ) •
    (ψ z.2 * chartPull surface.regularFlat a e z) ∂ν) =
    -(∫ z : Plane × Direction, φ z.1 • (ψ z.2 * chartPull surface.regularFlat b e z) ∂ν)
  rw [integral_congr_ae (Eventually.of_forall hA),integral_congr_ae (Eventually.of_forall hB)]
  rw [integral_finsetSum _ (fun i _ => (hi i).1),integral_finsetSum _ (fun i _ => (hi i).2)]
  calc
    _ = ∑ i, -(∫ z, R i z ∂ν) := Finset.sum_congr rfl (fun i _ => hg i)
    _ = _ := Finset.sum_neg_distrib _

#print axioms q32_atlasAxis_test_of_aux_germ
#print axioms q32_axisOn_of_atlas_germs
end Q32.FlatSurface.FourierParallel
