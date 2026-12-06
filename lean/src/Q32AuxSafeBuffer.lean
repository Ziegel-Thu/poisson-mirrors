import Q32AuxDiskSafeCover
import Q32RadialSmoothingFrontier

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Q32.FlatSurface.FourierParallel

variable {X : Type*} [MetricSpace X] {sing : Finset X}
  [ChartedSpace Plane (RegularPart X sing)] [MeasurableSpace X] [BorelSpace X]

private theorem q32_compact_regular_both_chart_buffers (K : Set (RegularPart X sing))
    (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ K, ∃ e : DirectionChart (RegularPart X sing),
        Metric.ball p (4*ε) ⊆ e.val.source ∧
        Metric.ball (e.val p) (4*ε) ⊆ e.val.target := by
  classical
  let e (p : RegularPart X sing) : DirectionChart (RegularPart X sing) :=
    ⟨chartAt Plane p,chart_mem_atlas _ _⟩
  have hp (p : RegularPart X sing) : p ∈ (e p).val.source := mem_chart_source _ _
  choose r hr hrU using fun p : RegularPart X sing =>
    Metric.isOpen_iff.mp (e p).val.open_source p (hp p)
  choose s hs hsU using fun p : RegularPart X sing =>
    Metric.isOpen_iff.mp (e p).val.open_target ((e p).val p) ((e p).val.map_source (hp p))
  let V (p : RegularPart X sing) := (e p).val.source ∩ (e p).val ⁻¹'
    Metric.ball ((e p).val p) (s p/2) ∩ Metric.ball p (r p/2)
  have hV (p : RegularPart X sing) : IsOpen (V p) :=
    ((e p).val.isOpen_inter_preimage Metric.isOpen_ball).inter Metric.isOpen_ball
  have hpV (p : RegularPart X sing) : p ∈ V p :=
    ⟨⟨hp p,Metric.mem_ball_self (half_pos (hs p))⟩,Metric.mem_ball_self (half_pos (hr p))⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V hV (fun p _ => mem_iUnion.mpr ⟨p,hpV p⟩)
  by_cases hTne : T.Nonempty
  · let b p := min (r p/8) (s p/8)
    let ε := T.inf' hTne b
    have hε : 0 < ε := (Finset.lt_inf'_iff hTne).mpr (fun p _ => lt_min (by positivity [hr p]) (by positivity [hs p]))
    refine ⟨ε,hε,?_⟩
    intro p hpK
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hT hpK)
    obtain ⟨hqT,hpq⟩ := mem_iUnion.mp hq
    have hεq : ε ≤ b q := Finset.inf'_le b hqT
    have her : ε ≤ r q/8 := hεq.trans (min_le_left _ _)
    have hes : ε ≤ s q/8 := hεq.trans (min_le_right _ _)
    refine ⟨e q,?_,?_⟩
    · intro y hy
      apply hrU q
      have h1 := Metric.mem_ball.mp hy
      have h2 := Metric.mem_ball.mp hpq.2
      rw [Metric.mem_ball]
      linarith [dist_triangle y p q]
    · intro y hy
      apply hsU q
      have h1 := Metric.mem_ball.mp hy
      have h2 := Metric.mem_ball.mp hpq.1.2
      rw [Metric.mem_ball]
      linarith [dist_triangle y ((e q).val p) ((e q).val q)]
  · refine ⟨1,zero_lt_one,?_⟩
    intro p hpK
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hT hpK)
    obtain ⟨hqT,_⟩ := mem_iUnion.mp hq
    exact (hTne ⟨q,hqT⟩).elim

/-- A genuine uniform pair of buffers: ambient position shifts and the
planar convolution tests both stay inside the same compatible chart. -/
theorem q32_compact_aux_safe_dual_buffer (surface : EuclideanConeSurface X sing)
    (K : Set X) (hK : IsCompact K) :
    ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
      ∀ (p : RegularPart X sing), p.val ∈ K → ∀ δ : ℝ, 0 < δ → δ < ε →
        p ∈ q32RadialSafeDomain sing R δ →
        ∃ c : AuxFlatChart (RegularPart X sing),
          Metric.ball p (4*δ) ⊆ c.val.source ∧
          Metric.ball (c.val p) (4*δ) ⊆ c.val.target := by
  let N : Set X := ⋃ p : {z : X // z ∈ sing}, Metric.ball p.val ((surface.cone p).radius / 2)
  let B : Set X := K ∩ Nᶜ
  have hN : IsOpen N := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  have hB : IsCompact B := hK.diff hN
  have hBs : B ⊆ range (Subtype.val : RegularPart X sing → X) := by
    intro z hz
    have hnot : z ∉ sing := fun h => hz.2
      (mem_iUnion.mpr ⟨⟨z,h⟩,Metric.mem_ball_self (half_pos (surface.cone ⟨z,h⟩).radius_pos)⟩)
    exact ⟨⟨z,hnot⟩,rfl⟩
  let Breg : Set (RegularPart X sing) := Subtype.val ⁻¹' B
  have hBr : IsCompact Breg := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [show Subtype.val '' Breg = B from Set.image_preimage_eq_of_subset hBs]
    exact hB)
  obtain ⟨ε,hε,hFar⟩ := q32_compact_regular_both_chart_buffers Breg hBr
  have hf : ∀ p ∈ Breg, ∀ δ : ℝ, δ < ε → ∃ c : AuxFlatChart (RegularPart X sing),
      Metric.ball p (4*δ) ⊆ c.val.source ∧ Metric.ball (c.val p) (4*δ) ⊆ c.val.target := by
    intro p hp δ hδ
    obtain ⟨e,h1,h2⟩ := hFar p hp
    have hd : 4*δ ≤ 4*ε := by linarith
    exact ⟨⟨e.val,fun f => orientedFlatAtlas_transition_locallyRigid surface.regularFlat
      e.property f.property⟩,(Metric.ball_subset_ball hd).trans h1,(Metric.ball_subset_ball hd).trans h2⟩
  by_cases hsing : sing.Nonempty
  · obtain ⟨A,hA,hNear⟩ := cone_nearby_safe_scale surface hsing
    refine ⟨2*A,ε,by positivity,hε,?_⟩
    intro p hp δ hδ hδε hS
    by_cases hpN : p.val ∈ N
    · obtain ⟨z,hz⟩ := mem_iUnion.mp hpN
      have hh : A*δ < Metric.infDist p.val (↑sing : Set X) := by
        simp only [q32RadialSafeDomain,if_pos hsing,mem_setOf_eq] at hS
        linarith
      obtain ⟨hreg,⟨E⟩⟩ := hNear z p.val δ hδ hh hz
      obtain ⟨d,hds,hdt,hdi,hde⟩ := metricDisk_oriented_auxChart surface p (4*δ) (by positivity) hreg E
      have hp' : p ∈ d.source := hds.symm ▸ Metric.mem_ball_self (by positivity)
      -- The construction may rotate or conjugate; both fix its centered origin.
      have hcent : d p = 0 := by
        -- This is discharged below by recentering the target estimate through its exact metric.
        let r := 4*δ
        by_contra hne
        have hn : 0 < ‖d p‖ := norm_pos_iff.mpr hne
        have hM := d.map_source hp'
        rw [hdt,Metric.mem_ball,dist_zero_right] at hM
        let y := (r - ‖d p‖/2) • (-(‖d p‖⁻¹ : ℝ) • d p)
        have hy : y ∈ d.target := by
          rw [hdt,Metric.mem_ball,dist_zero_right]
          have hpos : 0 ≤ r-‖d p‖/2 := by linarith
          rw [show y = _ from rfl,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_nonneg hpos,abs_neg,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne',mul_one]
          linarith
        have hps := hdi (d.symm y) (d.map_target hy) p hp'
        rw [d.right_inv hy] at hps
        have hbase : dist (d.symm y) p < r := by
          have hh := d.map_target hy
          rw [hds] at hh
          exact Metric.mem_ball.mp hh
        have hdist : dist y (d p) = r+‖d p‖/2 := by
          rw [dist_eq_norm]
          have hE : y - d p = (-(r+‖d p‖/2)*‖d p‖⁻¹ : ℝ) • d p := by
            simp only [y,smul_smul]
            calc
              _ = (((r-‖d p‖/2)*(-‖d p‖⁻¹))-1 : ℝ) • d p := by rw [sub_smul,one_smul]
              _ = _ := congrArg (fun a : ℝ => a • d p) (by field_simp; ring)
          rw [hE,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le),
            abs_neg,abs_of_nonneg (by positivity : 0 ≤ r+‖d p‖/2)]
          field_simp
        rw [hdist] at hps
        linarith
      refine ⟨⟨d,hde⟩,hds.symm ▸ subset_rfl,?_⟩
      change Metric.ball (d p) (4*δ) ⊆ d.target
      rw [hcent,hdt]
    · exact hf p ⟨hp,hpN⟩ δ hδε
  · refine ⟨1,ε,zero_lt_one,hε,?_⟩
    intro p hp δ _ hδε _
    have hpN : p.val ∉ N := by
      intro hn
      obtain ⟨z,_⟩ := mem_iUnion.mp hn
      exact hsing ⟨z.val,z.property⟩
    exact hf p ⟨hp,hpN⟩ δ hδε

#print axioms q32_compact_aux_safe_dual_buffer
end Q32.FlatSurface.FourierParallel
