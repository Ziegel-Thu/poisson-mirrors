import Q32RadialAxesSplit

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff Manifold
namespace Q32.FlatSurface

theorem q32_phaseCutoffJet_continuous {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] (h : OrientedFlatAtlas M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ) (ξ : Plane) :
    Continuous (q32_phaseCutoffJet h ψ hψ ξ) := by
  apply continuous_def.mpr
  intro U hU
  apply (directionBundle_isOpen_iff h _).mpr
  intro e
  have hd := (q32_chartCoordinate_smooth h e ψ hψ).continuousOn_fderiv_of_isOpen
    e.val.open_target (by simp)
  have hd' : Continuous (fun p : e.val.source =>
      fderiv ℝ (fun z => ψ (e.val.symm z)) (e.val p.val)) :=
    hd.restrict.comp ((e.val.continuousOn.restrict).subtype_mk
      (fun p => e.val.map_source p.property))
  have hv : Continuous directionVector := by
    have hfun : directionVector = fun θ : Direction => (θ.cos : ℂ) + (θ.sin : ℂ)*Complex.I := by
      funext θ
      exact Real.Angle.coe_toCircle θ
    rw [hfun]
    exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)
  have hC : Continuous (q32_phaseCutoffJet h ψ hψ ξ ∘ directionChartMap h e) :=
    (hd'.comp continuous_fst).clm_apply ((hv.comp continuous_snd).mul continuous_const)
  exact hU.preimage hC

namespace FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

/-- The metric Lipschitz bound of a smooth base function transfers to
the actual phase directions. Only local isometry of the real chart
is used, not any global Euclidean coordinate choice. -/
theorem q32_phaseCutoffJet_norm_le_of_Lipschitz (surface : EuclideanConeSurface X sing)
    (f : X → ℝ) (C : ℝ≥0) (hC : LipschitzWith C f)
    (hf : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (fun x : RegularPart X sing => f x.val))
    (ξ : Plane) (hξ : ‖ξ‖ ≤ 1) (q : RegularPhase surface) :
    ‖q32_phaseCutoffJet surface.regularFlat (fun x : RegularPart X sing => f x.val) hf ξ q‖ ≤ C := by
  induction q using Quotient.inductionOn with
  | _ p =>
    rcases p with ⟨e,x,hx,θ⟩
    obtain ⟨U,hU,hxU,hUs,hI⟩ := surface.regular_local_metric e.val e.property x hx
    let V := e.val '' U
    have hV : IsOpen V := e.val.isOpen_image_of_subset_source hU hUs
    have hxV : e.val x ∈ V := ⟨x,hxU,rfl⟩
    let F (z : Plane) := f (e.val.symm z).val
    have hl : LipschitzOnWith C F V := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      change dist (f (e.val.symm (e.val u)).val) (f (e.val.symm (e.val v)).val) ≤
        (C : ℝ) * dist (e.val u) (e.val v)
      rw [e.val.left_inv (hUs hu),e.val.left_inv (hUs hv)]
      have hh := hI.dist_eq (⟨u,hu⟩ : U) ⟨v,hv⟩
      change dist (e.val u) (e.val v) = dist u.val v.val at hh
      rw [hh]
      exact hC.dist_le_mul _ _
    have hd := norm_fderiv_le_of_lipschitzOn ℝ (hV.mem_nhds hxV) hl
    change ‖(fderiv ℝ F (e.val x)) (directionVector θ * ξ)‖ ≤ C
    calc
      _ ≤ ‖fderiv ℝ F (e.val x)‖ * ‖directionVector θ * ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C := by
        rw [norm_mul,norm_directionVector,one_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hξ).trans hd

/-- Smoothness in the cone collar is the only remaining geometric input.
Once given, actual jet measurability and the scaled bounds are proved. -/
def Q32RadialSmoothLeaf (surface : EuclideanConeSurface X sing) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ ε : ℝ, 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → δ < ε →
      (∀ p : {x : X // x ∈ sing}, (R+1)*δ < (surface.cone p).radius) →
      ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (fun x : RegularPart X sing => q32RadialCutoff sing R δ x.val)

theorem q32_radialJetGeometry_of_smooth (surface : EuclideanConeSurface X sing)
    (h : Q32RadialSmoothLeaf surface) : Q32RadialJetGeometryLeaf surface := by
  letI : ProperSpace X := surface.proper
  intro R hR
  obtain ⟨ε,hε,hs⟩ := h R hR
  obtain ⟨C,hC⟩ := q32_radialCutoff_lipschitz sing
  refine ⟨C,ε,C.coe_nonneg,hε,?_⟩
  intro δ hδ hδε hc
  let hf := hs δ hδ hδε hc
  refine ⟨⟨hf,?_ ,?_⟩⟩
  · intro ξ
    exact (q32_phaseCutoffJet_continuous surface.regularFlat _ hf ξ).measurable
  · intro ξ hξ q
    have hh := q32_phaseCutoffJet_norm_le_of_Lipschitz surface _ _ (hC R δ hδ) hf ξ hξ q
    simpa only [NNReal.coe_mul,Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le),div_eq_mul_inv] using hh

#print axioms q32_phaseCutoffJet_continuous
#print axioms q32_phaseCutoffJet_norm_le_of_Lipschitz
#print axioms q32_radialJetGeometry_of_smooth
end FourierParallel
end Q32.FlatSurface
