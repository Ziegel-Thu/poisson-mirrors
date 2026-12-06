import Q32StokesChartTest

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace Q32.FlatSurface

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]

private theorem q32_chartDirectional_congr (h : OrientedFlatAtlas M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (u v : DirectionRepresentative M) (hr : directionRel h u v) (ξ : Plane) :
    fderiv ℝ (fun z => ψ (u.chart.val.symm z)) (u.chart.val u.point)
      (directionVector u.angle * ξ) =
    fderiv ℝ (fun z => ψ (v.chart.val.symm z)) (v.chart.val v.point)
      (directionVector v.angle * ξ) := by
  rcases u with ⟨e,p,he,a⟩
  rcases v with ⟨f,q,hf,b⟩
  obtain ⟨hp,hb⟩ := hr
  change p = q at hp
  subst q
  let g := flatChartMotion h e.property f.property p he hf
  change b = a + g.angle at hb
  obtain ⟨U,hU,hx,hUs,heg⟩ := flatChartMotion_spec h e.property f.property p he hf
  have hgx : g.apply (e.val p) = f.val p := flatChartMotion_apply h e.property f.property p he hf
  let F (z : Plane) := ψ (f.val.symm z)
  let E (z : Plane) := ψ (e.val.symm z)
  have hE : (fun z => F (g.apply z)) =ᶠ[𝓝 (e.val p)] E := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hzF : e.val.symm z ∈ f.val.source := ((hUs hz) :
        z ∈ (e.val.symm.trans f.val).source).2
    change ψ (f.val.symm (g.apply z)) = ψ (e.val.symm z)
    rw [← heg hz]
    change ψ (f.val.symm (f.val (e.val.symm z))) = ψ (e.val.symm z)
    rw [f.val.left_inv hzF]
  let L : Plane →L[ℝ] Plane := ContinuousLinearMap.mul ℝ ℂ (g.rotation : ℂ)
  have hL : HasFDerivAt g.apply L (e.val p) := by
    change HasFDerivAt (fun z : Plane => L z + g.translation) L (e.val p)
    exact L.hasFDerivAt.add_const _
  have hF : DifferentiableAt ℝ F (f.val p) :=
    ((q32_chartCoordinate_smooth h f ψ hψ _ (f.val.map_source hf)).contDiffAt
      (f.val.open_target.mem_nhds (f.val.map_source hf))).differentiableAt (by simp)
  have hcomp := (hgx ▸ hF.hasFDerivAt).comp (e.val p) hL
  have heq := (hcomp.congr_of_eventuallyEq hE.symm).fderiv
  change (fderiv ℝ E (e.val p)) (directionVector a * ξ) =
    (fderiv ℝ F (f.val p)) (directionVector b * ξ)
  rw [heq,hgx]
  change (fderiv ℝ F (f.val p)) ((g.rotation : ℂ) * (directionVector a * ξ)) = _
  rw [hb]
  congr 1
  simp only [directionVector, Real.Angle.toCircle_add,Circle.coe_mul,OrientedRigidMotion.rotation]
  ring

/-- An arbitrary flat directional derivative of a smooth base multiplier,
defined on the genuine quotient phase space. ξ=1 is X; ξ=I is Y. -/
def q32_phaseCutoffJet (h : OrientedFlatAtlas M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (ξ : Plane) : DirectionBundle h → ℝ :=
  Quotient.lift (fun u => fderiv ℝ (fun z => ψ (u.chart.val.symm z)) (u.chart.val u.point)
    (directionVector u.angle * ξ)) (fun u v hr => q32_chartDirectional_congr h ψ hψ u v hr ξ)

theorem q32_phaseCutoffJet_chart (h : OrientedFlatAtlas M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (ξ : Plane) (e : DirectionChart M) (p : M) (hp : p ∈ e.val.source) (θ : Direction) :
    q32_phaseCutoffJet h ψ hψ ξ (directionMk h e p hp θ) =
      fderiv ℝ (fun z => ψ (e.val.symm z)) (e.val p) (directionVector θ * ξ) := rfl

theorem q32_phaseCutoffJet_sum_zero {ι : Type*} [Fintype ι]
    (h : OrientedFlatAtlas M) (ψ : ι → M → ℝ)
    (hψ : ∀ i, ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ (ψ i))
    (D : Set M) (hD : IsOpen D) (hone : ∀ x ∈ D, ∑ i, ψ i x = 1)
    (ξ : Plane) (q : DirectionBundle h) (hq : directionProj h q ∈ D) :
    ∑ i, q32_phaseCutoffJet h (ψ i) (hψ i) ξ q = 0 := by
  induction q using Quotient.inductionOn with
  | _ v =>
    rcases v with ⟨e,p,hp,θ⟩
    change p ∈ D at hq
    change ∑ i, fderiv ℝ (fun z => ψ i (e.val.symm z)) (e.val p)
      (directionVector θ * ξ) = 0
    let F (i : ι) (z : Plane) := ψ i (e.val.symm z)
    have hF (i : ι) : DifferentiableAt ℝ (F i) (e.val p) :=
      ((q32_chartCoordinate_smooth h e (ψ i) (hψ i) _ (e.val.map_source hp)).contDiffAt
        (e.val.open_target.mem_nhds (e.val.map_source hp))).differentiableAt (by simp)
    have hH : (fun z => ∑ i, F i z) =ᶠ[𝓝 (e.val p)] (fun _ => (1 : ℝ)) := by
      let V := e.val.target ∩ e.val.symm ⁻¹' D
      have hV : IsOpen V := e.val.isOpen_inter_preimage_symm hD
      have hp' : e.val p ∈ V := ⟨e.val.map_source hp,by
        change e.val.symm (e.val p) ∈ D
        rwa [e.val.left_inv hp]⟩
      filter_upwards [hV.mem_nhds hp'] with z hz
      exact hone _ hz.2
    have hh := hH.fderiv_eq (𝕜 := ℝ)
    have hzero : fderiv ℝ (fun _ : Plane => (1 : ℝ)) (e.val p) = 0 := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (e.val p)).fderiv
    rw [fderiv_fun_sum (fun i _ => hF i), hzero] at hh
    have hw := congrArg (fun L : Plane →L[ℝ] ℝ => L (directionVector θ * ξ)) hh
    simpa only [sum_apply,zero_apply] using hw

theorem q32_phase_wirtinger_jet_algebra (L : Plane →L[ℝ] ℝ) (v : Plane) :
    (((L v : ℝ) : ℂ) - Complex.I * (L (v * Complex.I) : ℂ))/2 =
      v * (((L 1 : ℝ) : ℂ) - Complex.I * (L Complex.I : ℂ))/2 ∧
    (((L v : ℝ) : ℂ) + Complex.I * (L (v * Complex.I) : ℂ))/2 =
      star v * (((L 1 : ℝ) : ℂ) + Complex.I * (L Complex.I : ℂ))/2 := by
  have hv : v = v.re • (1 : Plane) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hi : v * Complex.I = (-v.im) • (1 : Plane) + v.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  have hv' : L v = v.re * L 1 + v.im * L Complex.I := by
    calc
      L v = L (v.re • (1 : Plane) + v.im • Complex.I) := congrArg L hv
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  have hi' : L (v * Complex.I) = -v.im * L 1 + v.re * L Complex.I := by
    rw [hi,map_add,map_smul,map_smul]
    rfl
  rw [hv',hi']
  constructor <;> apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,
      Complex.star_def] <;> ring

theorem q32_phaseCutoffJet_zero_off_tsupport (h : OrientedFlatAtlas M)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ)) ∞ ψ)
    (ξ : Plane) (q : DirectionBundle h) (hq : directionProj h q ∉ tsupport ψ) :
    q32_phaseCutoffJet h ψ hψ ξ q = 0 := by
  induction q using Quotient.inductionOn with
  | _ v =>
    rcases v with ⟨e,p,hp,θ⟩
    change p ∉ tsupport ψ at hq
    change fderiv ℝ (fun z => ψ (e.val.symm z)) (e.val p) (directionVector θ * ξ) = 0
    let V := e.val.target ∩ e.val.symm ⁻¹' (tsupport ψ)ᶜ
    have hV : IsOpen V := e.val.isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl
    have hp' : e.val p ∈ V := ⟨e.val.map_source hp,by
      change e.val.symm (e.val p) ∉ tsupport ψ
      rwa [e.val.left_inv hp]⟩
    have hh : (fun z => ψ (e.val.symm z)) =ᶠ[𝓝 (e.val p)] fun _ => (0 : ℝ) := by
      filter_upwards [hV.mem_nhds hp'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz.2
    rw [hh.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (e.val p)).fderiv,zero_apply]

#print axioms q32_phaseCutoffJet_zero_off_tsupport
#print axioms q32_phase_wirtinger_jet_algebra
#print axioms q32_phaseCutoffJet_sum_zero
#print axioms q32_phaseCutoffJet_chart
#print axioms q32_phaseCutoffJet
end Q32.FlatSurface
