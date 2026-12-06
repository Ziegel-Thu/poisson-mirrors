import Q32AuxWeakGerm

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace Q32.FlatSurface.FourierParallel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance : IsProbabilityMeasure angleHaar := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi))
  infer_instance

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

theorem q32_aux_axis_test_integrable (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (c : AuxFlatChart (RegularPart X sing))
    (a b : PhaseL2 surface μ) (ξ : Plane)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ c.val.target) (ψ : Direction → ℂ) (hψ : Continuous ψ) :
    Integrable (fun z => fderiv ℝ φ z.1 (directionVector z.2*ξ) •
      (ψ z.2 * auxChartPull surface.regularFlat a c z))
      (((volume : Measure Plane).restrict c.val.target).prod angleHaar) ∧
    Integrable (fun z => φ z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z))
      (((volume : Measure Plane).restrict c.val.target).prod angleHaar) := by
  have hv : Continuous directionVector := by
    have hfun : directionVector = fun θ : Direction => (θ.cos : ℂ) + (θ.sin : ℂ)*Complex.I := by
      funext θ
      exact Real.Angle.coe_toCircle θ
    rw [hfun]
    exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)
  have hd : Continuous (fun z : Plane × Direction => fderiv ℝ φ z.1 (directionVector z.2*ξ)) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      ((hv.comp continuous_snd).mul continuous_const)
  constructor
  · simpa only [smul_mul_assoc] using
      q32_boundedChartTest_mul_integrable c.val.target (tsupport φ) c.val.open_target hφc hφs _
        (auxChartPull_memLp_two surface μ c a)
        (fun w => (fderiv ℝ φ w.1 (directionVector w.2 * ξ)) • ψ w.2)
        (hd.smul (hψ.comp continuous_snd)) (fun z hz => by
          rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply,zero_smul])
  · simpa only [smul_mul_assoc] using
      q32_boundedChartTest_mul_integrable c.val.target (tsupport φ) c.val.open_target hφc hφs _
        (auxChartPull_memLp_two surface μ c b) (fun w => φ w.1 • ψ w.2)
        ((hφ.continuous.comp continuous_fst).smul (hψ.comp continuous_snd)) (fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport hz,zero_smul])

/-- Auxiliary compatible charts inherit the actual local distributional
equation. Each test is decomposed over finitely many rigid germs, so no
global affine transition across the overlap is assumed. -/
theorem q32_auxAxis_of_atlas (surface : EuclideanConeSurface X sing)
    (μ : FlatMeasures surface.regularFlat) (a b : PhaseL2 surface μ) (ξ : Plane)
    (h : HasLocalAxisOn surface a b ξ univ) (c : AuxFlatChart (RegularPart X sing)) :
    HasAuxAxis surface a b ξ c := by
  intro φ hφ hφc hφs ψ hψ
  let K := tsupport φ
  let e (z : K) : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane (c.val.symm z.val),chart_mem_atlas _ _⟩
  have hpc (z : K) : c.val.symm z.val ∈ c.val.source := c.val.map_target (hφs z.property)
  have hpe (z : K) : c.val.symm z.val ∈ (e z).val.source := mem_chart_source _ _
  let A (z : K) := auxDiskMotion c (e z) (c.val.symm z.val) (hpc z) (hpe z)
  have hU (z : K) : ∃ U : Set Plane, IsOpen U ∧ z.val ∈ U ∧
      U ⊆ (c.val.symm.trans (e z).val).source ∧
      EqOn (c.val.symm.trans (e z).val) (A z).apply U := by
    simpa only [c.val.right_inv (hφs z.property)] using
      auxDiskMotion_spec c (e z) _ (hpc z) (hpe z)
  choose U hUo hUz hUs hUa using hU
  obtain ⟨N,id,f,hf,hs⟩ := q32_plane_test_partition U hUo φ hφ hφc
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hUz ⟨x,hx⟩⟩)
  let ν := ((volume : Measure Plane).restrict c.val.target).prod angleHaar
  let L (i : Fin N) (z : Plane × Direction) := fderiv ℝ (f i) z.1 (directionVector z.2 * ξ) •
    (ψ z.2 * auxChartPull surface.regularFlat a c z)
  let R (i : Fin N) (z : Plane × Direction) := f i z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z)
  have hi (i : Fin N) := q32_aux_axis_test_integrable surface μ c a b ξ (f i)
    (hf i).1 (hf i).2.1 ((hf i).2.2.trans (inter_subset_left.trans hφs)) ψ hψ
  have hg (i : Fin N) : (∫ z, L i z ∂ν) = -(∫ z, R i z ∂ν) :=
    q32_auxAxis_test_of_atlas_germ surface a b ξ c (e (id i)) (U (id i)) (hUo _)
      (hUs _) (A (id i)) (hUa _) h (f i) (hf i).1 (hf i).2.1
      ((hf i).2.2.trans inter_subset_right) ψ hψ
  have hA (z : Plane × Direction) :
      fderiv ℝ φ z.1 (directionVector z.2*ξ) • (ψ z.2 * auxChartPull surface.regularFlat a c z) =
        ∑ i, L i z := by
    rw [show φ = fun x => ∑ i, f i x from funext hs,
      fderiv_fun_sum (fun i _ => (hf i).1.differentiable (by simp) z.1),sum_apply,Finset.sum_smul]
  have hB (z : Plane × Direction) :
      φ z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z) = ∑ i, R i z := by
    rw [hs z.1,Finset.sum_smul]
  change (∫ z : Plane × Direction, fderiv ℝ φ z.1 (directionVector z.2*ξ) •
    (ψ z.2 * auxChartPull surface.regularFlat a c z) ∂ν) =
    -(∫ z : Plane × Direction, φ z.1 • (ψ z.2 * auxChartPull surface.regularFlat b c z) ∂ν)
  rw [integral_congr_ae (Eventually.of_forall hA),integral_congr_ae (Eventually.of_forall hB)]
  rw [integral_finsetSum _ (fun i _ => (hi i).1),integral_finsetSum _ (fun i _ => (hi i).2)]
  calc
    _ = ∑ i, -(∫ z, R i z ∂ν) := Finset.sum_congr rfl (fun i _ => hg i)
    _ = _ := Finset.sum_neg_distrib _

#print axioms q32_auxAxis_of_atlas
end Q32.FlatSurface.FourierParallel
