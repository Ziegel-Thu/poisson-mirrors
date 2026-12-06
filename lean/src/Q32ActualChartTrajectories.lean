import Q32ActualChartGerms

noncomputable section
open Set Filter Topology
open scoped Topology
namespace Q32.FlatSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- This uses a chosen chart only to define a total representative for one
germ. No continuity or measure property of the choice of chart is required. -/
def q32_chartKernel (h : OrientedFlatAtlas M) (t : ℝ) (z : DirectionBundle h) :
    DirectionBundle h :=
  let p := directionProj h z
  let e : DirectionChart M := ⟨chartAt Plane p,chart_mem_atlas _ _⟩
  let hp : p ∈ e.val.source := mem_chart_source _ _
  let θ := (directionLocalEquiv h e ⟨z,hp⟩).2
  q32_chartStep h e p hp θ t

theorem q32_chartKernel_germ (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Direction) :
    (fun t => q32_chartKernel h t (directionMk h e p hp θ)) =ᶠ[𝓝 0]
      q32_chartStep h e p hp θ := by
  let j : DirectionChart M := ⟨chartAt Plane p,chart_mem_atlas _ _⟩
  have hj : p ∈ j.val.source := mem_chart_source _ _
  have hk : ∀ t, q32_chartKernel h t (directionMk h e p hp θ) =
      q32_chartStep h j p hj (θ+(flatChartMotion h e.property j.property p hp hj).angle) t := by
    intro t
    unfold q32_chartKernel
    simp only [directionProj_mk]
    change q32_chartStep h j p hj
      (directionLocalEquiv h j ⟨directionMk h e p hp θ, by simpa using hj⟩).2 t = _
    rw [directionLocalEquiv_mk_change]
  have hnear : (fun t => q32_chartKernel h t (directionMk h e p hp θ)) =ᶠ[𝓝 0]
      q32_chartStep h j p hj (θ+(flatChartMotion h e.property j.property p hp hj).angle) :=
    Filter.Eventually.of_forall hk
  exact hnear.trans (q32_chartStep_germ_change h e j p hp hj θ).symm

/-- On its actual chart domain the totalized line has the ordinary
continuity of a Euclidean line followed by the inverse chart. -/
theorem q32_chartStep_continuousOn (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Direction) :
    ContinuousOn (q32_chartStep h e p hp θ)
      {t | e.val p + t • directionVector θ ∈ e.val.target} := by
  let V := {t : ℝ | e.val p + t • directionVector θ ∈ e.val.target}
  let w (t : ℝ) := e.val p + t • directionVector θ
  have hw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hi : ContinuousOn (fun t => e.val.symm (w t)) V :=
    e.val.symm.continuousOn.comp hw.continuousOn (fun _ ht => ht)
  have hc : Continuous (fun t : V => (⟨e.val.symm (w t.val),e.val.map_target t.property⟩ :
      e.val.source)) := hi.restrict.subtype_mk _
  apply continuousOn_iff_continuous_restrict.mpr
  have heq : V.restrict (q32_chartStep h e p hp θ) =
      fun t : V => directionChartMap h e (⟨e.val.symm (w t.val), e.val.map_target t.property⟩,θ) := by
    funext t
    exact dif_pos t.property
  rw [heq]
  exact (directionChartMap_continuous h e).comp (hc.prodMk continuous_const)

/-- On genuine chart times the same local line is also a solution to
the single canonical germ, with the correct recentering at every time. -/
theorem q32_chartStep_recenter_germ (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Direction) (t : ℝ)
    (ht : e.val p + t • directionVector θ ∈ e.val.target) :
    ∀ᶠ r : ℝ in 𝓝 t, q32_chartStep h e p hp θ r =
      q32_chartKernel h (r-t) (q32_chartStep h e p hp θ t) := by
  let w (u : ℝ) := e.val p + u • directionVector θ
  let q := e.val.symm (w t)
  let hq : q ∈ e.val.source := e.val.map_target ht
  have hpt : q32_chartStep h e p hp θ t = directionMk h e q hq θ := dif_pos ht
  rw [hpt]
  have hc : Tendsto (fun r : ℝ => r-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r-t) (𝓝 t) (𝓝 (t-t)) from
      tendsto_id.sub tendsto_const_nhds)
  have hr : ∀ᶠ r : ℝ in 𝓝 t, w r ∈ e.val.target :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (e.val.open_target.mem_nhds ht)
  filter_upwards [hr,hc.eventually (q32_chartKernel_germ h e q hq θ)] with r hrt he
  change q32_chartKernel h (r-t) (directionMk h e q hq θ) =
    q32_chartStep h e q hq θ (r-t) at he
  rw [he]
  have hx : e.val q + (r-t) • directionVector θ = w r := by
    change e.val (e.val.symm (w t)) + (r-t) • directionVector θ = w r
    rw [e.val.right_inv ht]
    change e.val p + t • directionVector θ + (r-t) • directionVector θ = e.val p + r • directionVector θ
    rw [sub_smul]
    abel
  unfold q32_chartStep
  dsimp only
  have hxmem : e.val q + (r-t) • directionVector θ ∈ e.val.target := hx.symm ▸ hrt
  rw [dif_pos hrt,dif_pos hxmem]
  congr 1
  exact congrArg e.val.symm hx.symm

/-- Every actual phase has a nonzero seed solution for the canonical germ. -/
theorem q32_chartTrajectory_seed (h : OrientedFlatAtlas M) (z : DirectionBundle h) :
    Nonempty (Q32LocalTrajectory (q32_chartKernel h) z) := by
  let p := directionProj h z
  let e : DirectionChart M := ⟨chartAt Plane p,chart_mem_atlas _ _⟩
  have hp : p ∈ e.val.source := mem_chart_source _ _
  let c := directionLocalEquiv h e ⟨z,hp⟩
  let θ := c.2
  have hrep : directionMk h e p hp θ = z := by
    have hc := congrArg Subtype.val ((directionLocalEquiv h e).symm_apply_apply ⟨z,hp⟩)
    have hb : (c.1 : M) = p := directionLocalEquiv_base h e ⟨z,hp⟩
    change directionMk h e c.1 c.1.property θ = z at hc
    exact (show directionMk h e p hp θ = directionMk h e c.1 c.1.property θ from by congr 1; exact hb.symm).trans hc
  let w (t : ℝ) := e.val p + t • directionVector θ
  have hw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hv : w 0 ∈ e.val.target := by simpa [w] using e.val.map_source hp
  have hopen : IsOpen (w ⁻¹' e.val.target) := e.val.open_target.preimage hw
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen 0 hv
  have hsub : Ioo (-ε) ε ⊆ w ⁻¹' e.val.target := by
    intro t ht
    exact hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using ht)
  refine ⟨{
    I := Ioo (-ε) ε, open_I := isOpen_Ioo, zero_I := ⟨neg_lt_zero.mpr hε,hε⟩
    interval := ordConnected_Ioo, path := q32_chartStep h e p hp θ
    continuous_path := (q32_chartStep_continuousOn h e p hp θ).mono hsub
    initial := (q32_chartStep_at_zero h e p hp θ).trans hrep
    local_step := fun t ht => q32_chartStep_recenter_germ h e p hp θ t (hsub ht) }⟩

#print axioms q32_chartKernel_germ
#print axioms q32_chartStep_continuousOn
#print axioms q32_chartStep_recenter_germ
#print axioms q32_chartTrajectory_seed
end Q32.FlatSurface
