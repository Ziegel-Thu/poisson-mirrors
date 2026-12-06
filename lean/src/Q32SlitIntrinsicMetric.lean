import Q32SlitIntrinsicReduction

noncomputable section
open Set
open scoped NNReal ENNReal unitInterval
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

variable (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
  (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
  (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)
  (hR : 0 < R)

theorem q32_slitDist_upper : Q32SlitDistUpper U F g R hpatch hR := by
  intro u v
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hp : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨A,hA,hAR⟩ := q32_slitTransport_nearMin F u.val v.val ε hp
  have hmap : Isometry (fun z : ↥positiveRealSlit => g.apply z.val) :=
    g.isometry.comp (isometry_subtype_coe : Isometry (Subtype.val : ↥positiveRealSlit → ℂ))
  let γ := A.map hmap.continuous
  have hγ : range γ ⊆ U := by
    rintro _ ⟨t,rfl⟩
    have hrad : (coneRawRadius (F.chart.symm (A t)).val : ℝ) < R := by
      rw [← F.radius,F.chart.apply_symm_apply]
      exact (hAR t).trans_lt (max_lt (u.property.trans (by linarith)) (v.property.trans (by linarith)))
    have hm := q32_slitTransport_into_patch U F g R hpatch hrad
    change g.apply (A t).val ∈ U
    simpa only [Homeomorph.apply_symm_apply] using hm
  refine (intrinsicEDist_le_pathELength U _ _ γ hγ).trans ?_
  change pathELength (A.map hmap.continuous) ≤ _
  rw [pathELength_map_isometry A hmap]
  simpa using hA

theorem q32_slitDist_lower : Q32SlitDistLower U F g R hpatch hR := by
  intro u v
  apply le_iInf
  intro a
  let x := q32SlitDomainPoint U F g R hpatch hR u
  let y := q32SlitDomainPoint U F g R hpatch hR v
  let γ : Path (x : ℂ) (y : ℂ) := a.val
  have hγ : range γ ⊆ U := a.property
  have hx : dist (x : ℂ) (g.apply 0) < R/4 := by
    change dist (g.apply (F.chart u.val).val) (g.apply 0) < _
    rw [g.isometry.dist_eq,dist_zero_right,F.radius]
    exact u.property
  by_cases hshort : pathELength γ < ENNReal.ofReal (3*R/4)
  · have hstay (t : unitInterval) : γ t ∈ Metric.ball (g.apply 0) R := by
      have hl : edist (γ t) (x : ℂ) ≤ pathELength γ := by
        simpa [pathELength] using (eVariationOn.edist_le (fun s : unitInterval => γ s)
          (mem_univ t) (mem_univ (0 : unitInterval)))
      have ht : dist (γ t) (x : ℂ) < 3*R/4 := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3*R/4)).mp
        rw [← edist_dist]
        exact hl.trans_lt hshort
      exact (dist_triangle (γ t) (x : ℂ) (g.apply 0)).trans_lt (by linarith)
    have hs (t : unitInterval) : g.symm.apply (γ t) ∈ positiveRealSlit := by
      have hpm : γ t ∈ U ∩ Metric.ball (g.apply 0) R := ⟨hγ ⟨t,rfl⟩,hstay t⟩
      rw [hpatch] at hpm
      obtain ⟨w,hw,he⟩ := hpm
      rw [← he, g.symm_apply_apply]
      exact hw.2
    let A : Path (F.chart u.val) (F.chart v.val) := {
      toFun := fun t => ⟨g.symm.apply (γ t),hs t⟩
      continuous_toFun := (g.symm.isometry.continuous.comp γ.continuous).subtype_mk _
      source' := by
        apply Subtype.ext
        change g.symm.apply (γ 0) = _
        rw [γ.source]
        exact g.symm_apply_apply _
      target' := by
        apply Subtype.ext
        change g.symm.apply (γ 1) = _
        rw [γ.target]
        exact g.symm_apply_apply _ }
    have hlen : pathELength A = pathELength γ := by
      unfold pathELength eVariationOn
      apply iSup_congr
      intro b
      apply Finset.sum_congr rfl
      intro j _
      exact g.symm.isometry.edist_eq _ _
    have hAb := edist_le_pathELength (A.map F.chart.symm.continuous)
    rw [q32_slitTransport_invPathLength,hlen] at hAb
    simpa only [Homeomorph.symm_apply_apply,Subtype.edist_eq] using hAb
  · have hx' : dist u.val.val (coneRawVertex (2 * (2 * Real.pi))) < R/4 := by
      rw [coneRaw_dist_eq,coneRawDist_vertex]
      exact u.property
    have hy' : dist v.val.val (coneRawVertex (2 * (2 * Real.pi))) < R/4 := by
      rw [coneRaw_dist_eq,coneRawDist_vertex]
      exact v.property
    apply le_trans _ (le_of_not_gt hshort)
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hd := dist_triangle u.val.val (coneRawVertex (2 * (2 * Real.pi))) v.val.val
    rw [dist_comm (coneRawVertex (2 * (2 * Real.pi))) v.val.val] at hd
    linarith

theorem q32_slit_completion_metric :
    Isometry (fun u : Q32SlitOpenTrunc (R/4) =>
      intrinsicCompletionInclusion U (IntrinsicDomain.mk (q32SlitDomainPoint U F g R hpatch hR u))) :=
  q32_slit_completion_embedding U F g R hpatch hR
    (q32_slitDist_upper U F g R hpatch hR) (q32_slitDist_lower U F g R hpatch hR)

#print axioms q32_slitDist_upper
#print axioms q32_slitDist_lower
#print axioms q32_slit_completion_metric
end Q32Legacy
