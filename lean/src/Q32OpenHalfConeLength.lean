import Q32ConeSlitArc

noncomputable section
open Set
open scoped NNReal ENNReal unitInterval
namespace Q32Legacy

theorem q32_openWedge_radial (β : ℝ) [Fact (0 < 2*β)]
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) {θ : ℝ} (hθ : θ ∈ Ioo 0 β)
    (t : unitInterval) :
    coneRawRadialPath r s (θ : AddCircle (2*β)) t ∈ coneWedgeOpenSet β := by
  have hseg : Path.segment (r : ℝ) (s : ℝ) t ∈ Ioi (0:ℝ) := by
    apply (convex_Ioi (𝕜 := ℝ) 0).segment_subset (NNReal.coe_pos.mpr hr) (NNReal.coe_pos.mpr hs)
    rw [← Path.range_segment]
    exact ⟨t,rfl⟩
  change coneRawMk (2*β) (Real.toNNReal (Path.segment (r : ℝ) (s : ℝ) t)) _ ∈ _
  exact ⟨_,Real.toNNReal_pos.mpr hseg,θ,hθ,rfl⟩

theorem q32_openWedge_chord (β : ℝ) [Fact (0 < 2*β)]
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) {u v : ℝ}
    (hu : u ∈ Ioo 0 β) (hv : v ∈ Ioo 0 β)
    (hlt : u < v) (ha : v-u ≤ (2*β)/2) (hπ : v-u < Real.pi) (t : unitInterval) :
    coneRawChordPath r s hlt ha hπ t ∈ coneWedgeOpenSet β := by
  let p : coneClosedPlaneSector u v :=
    ⟨coneSectorPolar r u,⟨r,u,⟨le_rfl,hlt.le⟩,rfl⟩⟩
  let q : coneClosedPlaneSector u v :=
    ⟨coneSectorPolar s v,⟨s,v,⟨hlt.le,le_rfl⟩,rfl⟩⟩
  let z : coneClosedPlaneSector u v :=
    ⟨Path.segment p.val q.val t,coneClosedPlaneSector_segment_mem hlt hπ p q t⟩
  obtain ⟨ρ,θ,hθ,_,he⟩ := coneClosedPlaneSectorToCone_witness (a := 2*β) z
  have heq : coneRawChordPath r s hlt ha hπ t = coneRawMk (2*β) ρ (θ : AddCircle (2*β)) := he
  have hρ : 0 < ρ := by
    by_contra! hh
    have h0 : ρ = 0 := le_antisymm hh bot_le
    have hvtx : coneRawMk (2*β) ρ (θ : AddCircle (2*β)) = coneRawVertex (2*β) :=
      (coneRawMk_eq_iff _ _ _ _).2 ⟨h0,Or.inl h0⟩
    exact coneRawChordPath_avoids_vertex r s hr hs hlt ha hπ t (heq.trans hvtx)
  exact ⟨ρ,hρ,θ,⟨hu.1.trans_le hθ.1,hθ.2.trans_lt hv.2⟩,heq⟩

private theorem q32_trans_path_pred {Y : Type*} [TopologicalSpace Y] {x y z : Y}
    (f : Path x y) (g : Path y z) (P : Y → Prop)
    (hf : ∀ t, P (f t)) (hg : ∀ t, P (g t)) (t : unitInterval) :
    P ((f.trans g) t) := by
  rw [Path.trans_apply]
  split <;> first | exact hf _ | exact hg _

/-- A near-minimizing path in the open half of the cone, including
positive-radius detours when a shortest path would pass through the apex. -/
theorem q32_openWedge_near_min (β : ℝ) (hβ : 0 < β) [Fact (0 < 2*β)]
    (x y : ConeWedgeOpen β) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : Path x.val y.val,
      pathELength γ ≤ edist x.val y.val + ENNReal.ofReal ε ∧
      ∀ t, γ t ∈ coneWedgeOpenSet β ∧
        (coneRawRadius (γ t) : ℝ) ≤ max (coneRawRadius x.val : ℝ) (coneRawRadius y.val : ℝ) := by
  obtain ⟨r,hr,u,hu,hx⟩ := x.property
  obtain ⟨s,hs,v,hv,hy⟩ := y.property
  have hradX : coneRawRadius x.val = r := by rw [hx,coneRawRadius_mk]
  have hradY : coneRawRadius y.val = s := by rw [hy,coneRawRadius_mk]
  let a := coneRawMk (2*β) r (u : AddCircle (2*β))
  let b := coneRawMk (2*β) s (v : AddCircle (2*β))
  suffices h : ∃ γ : Path a b, pathELength γ ≤ edist a b + ENNReal.ofReal ε ∧
      ∀ t, γ t ∈ coneWedgeOpenSet β ∧ (coneRawRadius (γ t) : ℝ) ≤ max (r : ℝ) (s : ℝ) by
    obtain ⟨γ,hγ,hb⟩ := h
    refine ⟨γ.cast hx hy, ?_,?_⟩
    · change pathELength γ ≤ _
      rw [hx,hy]
      exact hγ
    · intro t
      rw [hradX,hradY]
      exact hb t
  have hwidth : |u-v| ≤ (2*β)/2 := by
    rw [abs_le]
    exact ⟨by linarith [hu.1,hv.2],by linarith [hv.1,hu.2]⟩
  have hdist : dist (u : AddCircle (2*β)) (v : AddCircle (2*β)) = |u-v| := by
    rw [dist_eq_norm,← QuotientAddGroup.mk_sub]
    apply (AddCircle.norm_coe_eq_abs_iff (2*β) (ne_of_gt (mul_pos two_pos hβ))).2
    simpa [abs_of_pos (mul_pos two_pos hβ)] using hwidth
  by_cases hsmall : |u-v| < Real.pi
  · rcases lt_trichotomy u v with hlt | heq | hgt
    · have ha : v-u ≤ (2*β)/2 := by rw [abs_le] at hwidth; linarith [hwidth.1]
      have hπ : v-u < Real.pi := by rw [abs_lt] at hsmall; linarith [hsmall.1]
      exact ⟨coneRawChordPath r s hlt ha hπ,
        (coneRawChordPath_length r s hlt ha hπ).trans_le le_self_add,
        fun t => ⟨q32_openWedge_chord β hr hs hu hv hlt ha hπ t,q32_cone_chord_in_radius r s hlt ha hπ t⟩⟩
    · have heb : b = coneRawMk (2*β) s (u : AddCircle (2*β)) := by simp [b,heq]
      let γ := coneRawRadialPath r s (u : AddCircle (2*β))
      refine ⟨γ.cast rfl heb,?_,fun t => ?_⟩
      · change pathELength γ ≤ _
        rw [heb]
        exact (coneRawRadialPath_length r s _).trans_le le_self_add
      · exact ⟨q32_openWedge_radial β hr hs hu t,q32_radial_path_in_radius r s _ t⟩
    · have ha : u-v ≤ (2*β)/2 := by rw [abs_le] at hwidth; linarith [hwidth.2]
      have hπ : u-v < Real.pi := by rw [abs_lt] at hsmall; linarith [hsmall.2]
      refine ⟨(coneRawChordPath s r hgt ha hπ).symm,?_,fun t => ?_⟩
      · rw [pathELength_symm,coneRawChordPath_length,edist_comm]
        exact le_self_add
      · rw [Path.symm_apply]
        exact ⟨q32_openWedge_chord β hs hr hv hu hgt ha hπ (unitInterval.symm t),
          (q32_cone_chord_in_radius s r hgt ha hπ (unitInterval.symm t)).trans_eq (max_comm _ _)⟩
  · let δ := min (min r s) (Real.toNNReal (ε/(|u-v|+1)))
    have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have hδs : δ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
    have hδ0 : 0 < δ := lt_min (lt_min hr hs) (Real.toNNReal_pos.mpr (by positivity))
    have hδbound : (δ : ℝ) ≤ ε/(|u-v|+1) := by
      have hh := NNReal.coe_le_coe.mpr (min_le_right (min r s) (Real.toNNReal (ε/(|u-v|+1))))
      rwa [Real.coe_toNNReal _ (by positivity)] at hh
    let A := coneRawRadialPath r δ (u : AddCircle (2*β))
    let B := q32_coneAngularPath β δ u v
    let C := coneRawRadialPath δ s (v : AddCircle (2*β))
    have hlarge : Real.pi ≤ dist (u : AddCircle (2*β)) (v : AddCircle (2*β)) := by
      rw [hdist]
      exact le_of_not_gt hsmall
    have hab : edist a b = ENNReal.ofReal ((r : ℝ)+(s : ℝ)) :=
      (coneRawViaVertexPath_minimizing r s _ _ hlarge).symm.trans
        (coneRawViaVertexPath_length r s _ _)
    have hA : pathELength A ≤ ENNReal.ofReal (r : ℝ) := by
      rw [coneRawRadialPath_length,(coneRawRadial_isometry (u : AddCircle (2*β))).edist_eq,
        edist_dist,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hδr))]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (NNReal.coe_nonneg _))
    have hC : pathELength C ≤ ENNReal.ofReal (s : ℝ) := by
      rw [coneRawRadialPath_length,(coneRawRadial_isometry (v : AddCircle (2*β))).edist_eq,
        edist_comm δ s,edist_dist,NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hδs))]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (NNReal.coe_nonneg _))
    have hB : pathELength B ≤ ENNReal.ofReal ε := by
      refine (q32_coneAngularPath_length β hβ δ (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).trans ?_
      rw [edist_dist,Real.dist_eq,← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg δ)]
      apply ENNReal.ofReal_le_ofReal
      have hh := (le_div_iff₀ (by positivity : 0 < |u-v|+1)).mp hδbound
      linarith [NNReal.coe_nonneg δ]
    refine ⟨(A.trans B).trans C,?_,?_⟩
    · rw [pathELength_trans,pathELength_trans,hab,ENNReal.ofReal_add
        (NNReal.coe_nonneg r) (NNReal.coe_nonneg s)]
      calc
        _ ≤ (ENNReal.ofReal (r : ℝ) + ENNReal.ofReal ε) + ENNReal.ofReal (s : ℝ) :=
          add_le_add (add_le_add hA hB) hC
        _ = _ := by ac_rfl
    · let P (z : ConeRaw (2*β)) := z ∈ coneWedgeOpenSet β ∧
        (coneRawRadius z : ℝ) ≤ max (r : ℝ) (s : ℝ)
      have hPA (t : unitInterval) : P (A t) := by
        exact ⟨q32_openWedge_radial β hr hδ0 hu t,(q32_radial_path_in_radius r δ _ t).trans
          (max_le (le_max_left _ _) ((NNReal.coe_le_coe.mpr hδr).trans (le_max_left _ _)))⟩
      have hPB (t : unitInterval) : P (B t) := by
        obtain ⟨hm,hρ⟩ := q32_coneAngularPath_mem_openWedge β δ hδ0 hu hv t
        exact ⟨hm,by rw [hρ]; exact (NNReal.coe_le_coe.mpr hδs).trans (le_max_right _ _)⟩
      have hPC (t : unitInterval) : P (C t) :=
        ⟨q32_openWedge_radial β hδ0 hs hv t,(q32_radial_path_in_radius δ s _ t).trans
          (max_le ((NNReal.coe_le_coe.mpr hδs).trans (le_max_right _ _)) (le_max_right _ _))⟩
      exact q32_trans_path_pred (A.trans B) C P (q32_trans_path_pred A B P hPA hPB) hPC

#print axioms q32_openWedge_near_min
end Q32Legacy
