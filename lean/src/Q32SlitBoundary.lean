import Q32SlitCompletionCover
import Q32ConeBankExact
import GeometryMirrorDoubleSpace

noncomputable section
open Set
open scoped NNReal
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

theorem q32_slit_polar_nonbank (F : Q32SlitTransport) (ρ : ℝ≥0) (θ : ℝ)
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    coneSectorPolar ρ θ ∈ positiveRealSlit ↔
      coneRawMk (2*(2*Real.pi)) ρ (θ : AddCircle (2*(2*Real.pi))) ∉
        q32ConeBanks (2 * Real.pi) := by
  let β := 2 * Real.pi
  have hβ : 0 < β := Real.two_pi_pos
  by_cases h : 0 < ρ ∧ θ ∈ Ioo 0 β
  · let z : Q32SlitWedge := ⟨_,⟨ρ,h.1,θ,h.2,rfl⟩⟩
    have hs : coneSectorPolar ρ θ ∈ positiveRealSlit := by
      rw [← F.polar z ρ θ h.1 h.2 rfl]
      exact (F.chart z).property
    refine ⟨fun _ hbank => ?_,fun _ => hs⟩
    obtain ⟨r,he | he⟩ := hbank
    · have he' : coneRawMk (2*β) ρ (θ : AddCircle (2*β)) =
          coneRawMk (2*β) r ((0:ℝ) : AddCircle (2*β)) := by simpa only [AddCircle.coe_zero] using he
      obtain ⟨_,h0 | ht⟩ := (coneWedgeMk_eq_iff β hβ ρ r θ 0 hθ ⟨le_rfl,hβ.le⟩).mp he'
      · exact h.1.ne' h0
      · exact h.2.1.ne' ht
    · obtain ⟨_,h0 | ht⟩ := (coneWedgeMk_eq_iff β hβ ρ r θ β hθ ⟨hβ.le,le_rfl⟩).mp he
      · exact h.1.ne' h0
      · exact h.2.2.ne ht
  · have hcases : ρ = 0 ∨ θ = 0 ∨ θ = β := by
      by_cases hr : ρ = 0
      · exact Or.inl hr
      · right
        by_contra! hh
        exact h ⟨lt_of_le_of_ne bot_le (Ne.symm hr),
          lt_of_le_of_ne hθ.1 hh.1.symm,lt_of_le_of_ne hθ.2 hh.2⟩
    have hdata : coneSectorPolar ρ θ ∉ positiveRealSlit ∧
        coneRawMk (2*β) ρ (θ : AddCircle (2*β)) ∈ q32ConeBanks β := by
      rcases hcases with hρ | rfl | ht
      · subst ρ
        exact ⟨by simp [positiveRealSlit,coneSectorPolar],
          ⟨0,Or.inl ((coneRawMk_eq_iff _ _ _ _).mpr ⟨rfl,Or.inl rfl⟩)⟩⟩
      · exact ⟨by simp [positiveRealSlit,coneSectorPolar],
          ⟨ρ,Or.inl (by rw [AddCircle.coe_zero])⟩⟩
      · subst θ
        exact ⟨by simp [β,positiveRealSlit,coneSectorPolar],⟨ρ,Or.inr rfl⟩⟩
    exact ⟨fun hh => (hdata.1 hh).elim,fun hh => (hh hdata.2).elim⟩

variable (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
  (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
  (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)
  (hR : 0 < R)

theorem q32_endpoint_closedImage_boundary (z : Q32EndpointClosed R) :
    q32_endpoint_closedImage U F g R hpatch hR z ∈ intrinsicCompletionBoundary U ↔
      z.val ∈ q32ConeBanks (2 * Real.pi) := by
  let P := q32_endpoint_closedImage U F g R hpatch hR
  obtain ⟨ρ,θ,hθ,hz⟩ := z.property.1
  have hp := q32_endpoint_closedImage_position U F g R hpatch hR z ρ θ hθ hz
  have hr : (coneSectorPolar ρ θ) ∈ Metric.ball (0:ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right,q32_polar_norm]
    have hρ : (ρ : ℝ) ≤ R/4 := by
      have hh : (coneRawRadius z.val : ℝ) ≤ R/4 := z.property.2
      rwa [hz,coneRawRadius_mk] at hh
    exact hρ.trans_lt (by linarith)
  have hrs : g.apply (coneSectorPolar ρ θ) ∈ Metric.ball (g.apply 0) R := by
    rwa [Metric.mem_ball,g.isometry.dist_eq]
  have he : g.apply (coneSectorPolar ρ θ) ∈ U ↔ coneSectorPolar ρ θ ∈ positiveRealSlit := by
    constructor
    · intro h
      have hj : g.apply (coneSectorPolar ρ θ) ∈ U ∩ Metric.ball (g.apply 0) R := ⟨h,hrs⟩
      rw [hpatch] at hj
      obtain ⟨w,hw,he⟩ := hj
      exact (g.isometry.injective he) ▸ hw.2
    · intro h
      have hj : g.apply (coneSectorPolar ρ θ) ∈ g.apply '' slitDisk R :=
        ⟨_,⟨hr,h⟩,rfl⟩
      rw [← hpatch] at hj
      exact hj.1
  change P z ∉ range (intrinsicCompletionInclusion U) ↔ _
  rw [intrinsicCompletion_range_eq_preimage]
  change intrinsicCompletionPosition U (P z) ∉ U ↔ _
  rw [hp,he,q32_slit_polar_nonbank F ρ θ hθ,← hz,not_not]

#print axioms q32_endpoint_closedImage_boundary
end Q32Legacy
