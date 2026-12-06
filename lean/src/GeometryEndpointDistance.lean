import GeometryMirrorEndpoint
import GeometryIntrinsicCompletion

/-! Quantitative shrinking-slit intrinsic distance at a mirror endpoint. -/

noncomputable section
open Set Filter
open scoped Topology ComplexOrder ENNReal

namespace Q32Legacy

/-- The negative half-radius point belongs to the slit and is a star centre. -/
private theorem slit_star (ρ : ℝ) (hρ : 0 < ρ) :
    (((-ρ / 2 : ℝ) : ℂ) ∈ slitDisk ρ) ∧
    StarConvex ℝ (((-ρ / 2 : ℝ) : ℂ)) (slitDisk ρ) := by
  let c : ℂ := ((-ρ / 2 : ℝ) : ℂ)
  have hc0 : c < 0 := by
    change ((-ρ / 2 : ℝ) : ℂ) < 0
    rw [← Complex.ofReal_zero, Complex.real_lt_real]
    linarith
  have hcb : c ∈ Metric.ball (0 : ℂ) ρ := by
    change ((-ρ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_neg, abs_of_pos hρ, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hs : StarConvex ℝ c (slitDisk ρ) := by
    have ht : StarConvex ℝ c (Metric.ball (0 : ℂ) ρ ∩ (Set.Ici (0 : ℂ))ᶜ) :=
      ((convex_ball (0 : ℂ) ρ).starConvex hcb).inter (starConvex_compl_Ici hc0)
    convert ht using 1
    ext z
    simp [slitDisk, Complex.nonneg_iff, eq_comm, and_comm]
  have hc : c ∈ slitDisk ρ := by
    refine ⟨hcb, ?_⟩
    intro hz
    have hneg : c.re < 0 := (Complex.neg_iff.mp hc0).1
    exact (not_le_of_gt hneg) hz.2
  exact ⟨hc, hs⟩

private theorem slit_mono {ρ R : ℝ} (h : ρ ≤ R) : slitDisk ρ ⊆ slitDisk R := by
  intro z hz
  exact ⟨Metric.ball_subset_ball h hz.1, hz.2⟩

/-- A rigid motion takes each actual star segment to the corresponding segment. -/
private theorem rigid_star_segment (g : OrientedRigidMotion) (ρ : ℝ) (hρ : 0 < ρ)
    {z : ℂ} (hz : z ∈ slitDisk ρ) :
    segment ℝ (g.apply (((-ρ / 2 : ℝ) : ℂ))) (g.apply z) ⊆
      g.apply '' slitDisk ρ := by
  intro w hw
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  refine ⟨a • (((-ρ / 2 : ℝ) : ℂ)) + b • z, ?_, ?_⟩
  · exact (slit_star ρ hρ).2.segment_subset hz ⟨a, b, ha, hb, hab, rfl⟩
  · simp only [OrientedRigidMotion.apply, Complex.real_smul, mul_add]
    have hab' : ((a : ℂ) + (b : ℂ)) = 1 := by exact_mod_cast hab
    have heq : (a : ℂ) * g.translation + (b : ℂ) * g.translation = g.translation := by
      rw [← add_mul, hab', one_mul]
    linear_combination -heq

/-- A chord from the shrinking negative half-radius point has length at most 3ρ/2. -/
private theorem slit_chord_bound (ρ : ℝ) (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ slitDisk ρ) :
    dist z (((-ρ / 2 : ℝ) : ℂ)) ≤ ρ + ρ / 2 := by
  have hzdist : dist z (0 : ℂ) < ρ := hz.1
  have hc : dist (0 : ℂ) (((-ρ / 2 : ℝ) : ℂ)) = ρ / 2 := by
    rw [dist_comm, dist_zero_right]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have h := dist_triangle z (0 : ℂ) (((-ρ / 2 : ℝ) : ℂ))
  linarith

/-- Any two points in a small slit disk join via two genuine contained chords. -/
theorem intrinsicEDist_le_three_mul_of_slit (U : Set ℂ)
    (g : OrientedRigidMotion) (R ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hSU : g.apply '' slitDisk R ⊆ U) (x y : U)
    (hx : (x : ℂ) ∈ g.apply '' slitDisk ρ)
    (hy : (y : ℂ) ∈ g.apply '' slitDisk ρ) :
    intrinsicEDist U x y ≤ ENNReal.ofReal (3 * ρ) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  let c : ℂ := (((-ρ / 2 : ℝ) : ℂ))
  have hsmall : g.apply '' slitDisk ρ ⊆ U := (Set.image_mono (slit_mono hρR)).trans hSU
  let m : U := ⟨g.apply c, hsmall ⟨c, (slit_star ρ hρ).1, rfl⟩⟩
  have hsegx : segment ℝ (x : ℂ) (m : ℂ) ⊆ U := by
    rw [← hax, segment_symm]
    exact (rigid_star_segment g ρ hρ ha).trans hsmall
  have hsegy : segment ℝ (m : ℂ) (y : ℂ) ⊆ U := by
    rw [← hby]
    exact (rigid_star_segment g ρ hρ hb).trans hsmall
  have hdx : dist (x : ℂ) (m : ℂ) ≤ ρ + ρ / 2 := by
    change dist (x : ℂ) (g.apply c) ≤ _
    rw [← hax, g.isometry.dist_eq]
    exact slit_chord_bound ρ hρ ha
  have hdy : dist (m : ℂ) (y : ℂ) ≤ ρ + ρ / 2 := by
    change dist (g.apply c) (y : ℂ) ≤ _
    rw [← hby, g.isometry.dist_eq, dist_comm]
    exact slit_chord_bound ρ hρ hb
  calc
    intrinsicEDist U x y ≤ intrinsicEDist U x m + intrinsicEDist U m y :=
      intrinsicEDist_triangle U x m y
    _ = edist (x : ℂ) (m : ℂ) + edist (m : ℂ) (y : ℂ) := by
      rw [intrinsicEDist_eq_edist_of_segment_subset U x m hsegx,
        intrinsicEDist_eq_edist_of_segment_subset U m y hsegy]
    _ = ENNReal.ofReal (dist (x : ℂ) (m : ℂ) + dist (m : ℂ) (y : ℂ)) := by
      rw [edist_dist, edist_dist, ENNReal.ofReal_add dist_nonneg dist_nonneg]
    _ ≤ ENNReal.ofReal (3 * ρ) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Large-slit membership plus proximity to the endpoint implies small-slit membership. -/
private theorem slit_small_of_near (g : OrientedRigidMotion) (R ρ : ℝ) {z : ℂ}
    (hz : z ∈ g.apply '' slitDisk R) (hnear : dist z (g.apply 0) < ρ) :
    z ∈ g.apply '' slitDisk ρ := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨w, ⟨?_, hw.2⟩, rfl⟩
  rw [g.isometry.dist_eq] at hnear
  exact hnear

/-- The finite intrinsic metric inherits the quantitative slit estimate. -/
private theorem slit_intrinsic_dist_bound (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (R ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hSU : g.apply '' slitDisk R ⊆ U) (x y : IntrinsicDomain U)
    (hx : intrinsicDomainPosition U x ∈ g.apply '' slitDisk ρ)
    (hy : intrinsicDomainPosition U y ∈ g.apply '' slitDisk ρ) :
    dist x y ≤ 3 * ρ := by
  rw [intrinsicDomain_dist_eq]
  have h := intrinsicEDist_le_three_mul_of_slit U g R ρ hρ hρR hSU x.point y.point hx hy
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (show 0 ≤ 3 * ρ by positivity)] at h'
  exact h'

/-- Physical convergence within the slit implies intrinsic Cauchy convergence. -/
theorem endpoint_slit_sequence_cauchy (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R)
    (hSU : g.apply '' slitDisk R ⊆ U) (x : ℕ → IntrinsicDomain U)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ g.apply '' slitDisk R)
    (hxp : Filter.Tendsto (fun n => intrinsicDomainPosition U (x n))
      Filter.atTop (nhds (g.apply 0))) : CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let ρ := min R (ε / 6)
  have hρ : 0 < ρ := lt_min hR (by positivity)
  have hρR : ρ ≤ R := min_le_left _ _
  have hρε : 3 * ρ < ε := by
    have h := min_le_right R (ε / 6)
    dsimp [ρ]
    linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hxp) ρ hρ
  refine ⟨N, ?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt _ hρε
  apply slit_intrinsic_dist_bound U g R ρ hρ hρR hSU
  · exact slit_small_of_near g R ρ (hx m) (hN m hm)
  · exact slit_small_of_near g R ρ (hx n) (hN n hn)

/-- Any two slit sequences with this physical limit asymptotically coincide. -/
theorem endpoint_slit_sequences_dist_tendsto_zero (U : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)]
    (g : OrientedRigidMotion) (R : ℝ) (hR : 0 < R)
    (hSU : g.apply '' slitDisk R ⊆ U) (x y : ℕ → IntrinsicDomain U)
    (hx : ∀ n, intrinsicDomainPosition U (x n) ∈ g.apply '' slitDisk R)
    (hy : ∀ n, intrinsicDomainPosition U (y n) ∈ g.apply '' slitDisk R)
    (hxp : Filter.Tendsto (fun n => intrinsicDomainPosition U (x n))
      Filter.atTop (nhds (g.apply 0)))
    (hyp : Filter.Tendsto (fun n => intrinsicDomainPosition U (y n))
      Filter.atTop (nhds (g.apply 0))) :
    Filter.Tendsto (fun n => dist (x n) (y n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ρ := min R (ε / 6)
  have hρ : 0 < ρ := lt_min hR (by positivity)
  have hρR : ρ ≤ R := min_le_left _ _
  have hρε : 3 * ρ < ε := by
    have h := min_le_right R (ε / 6)
    dsimp [ρ]
    linarith
  obtain ⟨Nx, hNx⟩ := (Metric.tendsto_atTop.mp hxp) ρ hρ
  obtain ⟨Ny, hNy⟩ := (Metric.tendsto_atTop.mp hyp) ρ hρ
  refine ⟨max Nx Ny, ?_⟩
  intro n hn
  have hbound := slit_intrinsic_dist_bound U g R ρ hρ hρR hSU (x n) (y n)
    (slit_small_of_near g R ρ (hx n) (hNx n (le_trans (le_max_left _ _) hn)))
    (slit_small_of_near g R ρ (hy n) (hNy n (le_trans (le_max_right _ _) hn)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact lt_of_le_of_lt hbound hρε

#print axioms slit_star
#print axioms slit_mono
#print axioms rigid_star_segment
#print axioms slit_chord_bound
#print axioms intrinsicEDist_le_three_mul_of_slit
#print axioms slit_small_of_near
#print axioms slit_intrinsic_dist_bound
#print axioms endpoint_slit_sequence_cauchy
#print axioms endpoint_slit_sequences_dist_tendsto_zero

end Q32Legacy
