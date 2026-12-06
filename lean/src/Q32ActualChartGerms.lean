import Q32LocalTrajectoryGlue

noncomputable section
open Classical
open Set Filter Topology
open scoped Topology
namespace Q32.FlatSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

instance q32_directionBundle_t2 [T2Space M] (h : OrientedFlatAtlas M) :
    T2Space (DirectionBundle h) := by
  constructor
  intro p q hpq
  by_cases hbase : directionProj h p = directionProj h q
  · let e : DirectionChart M := ⟨chartAt Plane (directionProj h p),chart_mem_atlas _ _⟩
    let S := {x : DirectionBundle h | directionProj h x ∈ e.val.source}
    have hp : p ∈ S := mem_chart_source _ _
    have hq : q ∈ S := by simpa only [S,mem_setOf_eq,← hbase] using hp
    letI : T2Space S := (directionLocalHomeomorph h e).isEmbedding.t2Space
    exact separated_by_isOpenEmbedding
      (isOpen_directionProj_source h e).isOpenEmbedding_subtypeVal
      (show (⟨p,hp⟩ : S) ≠ ⟨q,hq⟩ from fun hh => hpq (congrArg Subtype.val hh))
  · exact separated_by_continuous (directionProj_continuous h) hbase

/-- A concrete straight evaluation in an atlas chart, totalized outside the target.
Only its genuine chart domain will be used. -/
def q32_chartStep (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Direction) (t : ℝ) : DirectionBundle h :=
  let w := e.val p + t • directionVector θ
  if hw : w ∈ e.val.target then
    directionMk h e (e.val.symm w) (e.val.map_target hw) θ
  else directionMk h e p hp θ

theorem q32_chartStep_at_zero (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Direction) :
    q32_chartStep h e p hp θ 0 = directionMk h e p hp θ := by
  simp [q32_chartStep,e.val.map_source hp,e.val.left_inv hp]

private theorem q32_rigid_translates_line (A : OrientedRigidMotion) (x : Plane)
    (θ : Direction) (t : ℝ) :
    A.apply (x + t • directionVector θ) = A.apply x + t • directionVector (θ+A.angle) := by
  have hdir : directionVector (θ + A.angle) =
      (A.rotation : ℂ) * directionVector θ := by
    simp only [directionVector, OrientedRigidMotion.rotation, Real.Angle.toCircle_add,
      Circle.coe_mul, mul_comm]
  rw [hdir]
  simp only [OrientedRigidMotion.apply, mul_add, mul_smul_comm]
  abel

/-- Actual chart evaluations agree as germs, including the angle in the
direction quotient, not merely the projected path on the surface. -/
theorem q32_chartStep_germ_change (h : OrientedFlatAtlas M) (i j : DirectionChart M)
    (p : M) (hi : p ∈ i.val.source) (hj : p ∈ j.val.source) (θ : Direction) :
    q32_chartStep h i p hi θ =ᶠ[𝓝 0]
      q32_chartStep h j p hj (θ + (flatChartMotion h i.property j.property p hi hj).angle) := by
  let A := flatChartMotion h i.property j.property p hi hj
  obtain ⟨V,hV,hpV,hVs,hAV⟩ := flatChartMotion_spec h i.property j.property p hi hj
  have h0 : (fun t : ℝ => i.val p + t • directionVector θ) 0 ∈ V := by simpa using hpV
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, i.val p + t • directionVector θ ∈ V :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (hV.mem_nhds h0)
  filter_upwards [hNear] with t ht
  let x := i.val p + t • directionVector θ
  have hx : x ∈ (i.val.symm.trans j.val).source := hVs ht
  have hxI : x ∈ i.val.target := hx.1
  let q := i.val.symm x
  have hqi : q ∈ i.val.source := i.val.map_target hxI
  have hqj : q ∈ j.val.source := hx.2
  have hjline : j.val q = j.val p + t • directionVector (θ+A.angle) := by
    change (i.val.symm.trans j.val) x = _
    rw [hAV ht,q32_rigid_translates_line, flatChartMotion_apply h i.property j.property p hi hj]
  have hJ : j.val p + t • directionVector (θ+A.angle) ∈ j.val.target :=
    hjline ▸ j.val.map_source hqj
  have hmotion : flatChartMotion h i.property j.property q hqi hqj = A := by
    apply flatLocalMotion_eq_of_local _ _ _ hV
    · change i.val (i.val.symm x) ∈ V
      rwa [i.val.right_inv hxI]
    · exact hAV
  have heq : directionMk h i q hqi θ = directionMk h j q hqj (θ+A.angle) := by
    apply (directionMk_eq_iff h i j q q hqi hqj _ _).2
    exact ⟨rfl,by change θ+A.angle = θ+_; rw [hmotion]⟩
  have hrev : j.val.symm (j.val p + t • directionVector (θ+A.angle)) = q := by
    rw [← hjline,j.val.left_inv hqj]
  unfold q32_chartStep
  dsimp only
  rw [dif_pos hxI,dif_pos hJ]
  exact heq.trans (by congr 1; exact hrev.symm)

#print axioms q32_directionBundle_t2
#print axioms q32_chartStep_at_zero
#print axioms q32_chartStep_germ_change
end Q32.FlatSurface
