import Q32LocalTrajectoryGlue

noncomputable section
open Set Filter Topology
open scoped Topology
namespace Q32.FlatSurface

variable {P : Type*} [TopologicalSpace P] [T2Space P]
  {step : ℝ → P → P}
variable (h : ∀ w, Nonempty (Q32LocalTrajectory step w))

def q32TrajectoryDomain : Set (ℝ × P) :=
  {p | p.1 ∈ (q32MaximalTrajectory h p.2).I}

def q32TrajectoryEval (p : ℝ × P) : P := (q32MaximalTrajectory h p.2).path p.1

def q32TrajectoryStable (p : ℝ × P) : Prop :=
  q32TrajectoryDomain h ∈ 𝓝 p ∧ ContinuousAt (q32TrajectoryEval h) p

theorem q32_trajectoryStable_comp (s t : ℝ) (z : P)
    (ht : q32TrajectoryStable h (t,z))
    (hs : q32TrajectoryStable h (s,q32TrajectoryEval h (t,z))) :
    q32TrajectoryStable h (s+t,z) := by
  let f (u : ℝ × P) := (t,u.2)
  let g (u : ℝ × P) := (u.1-t,q32TrajectoryEval h (f u))
  have hf : Continuous f := continuous_const.prodMk continuous_snd
  have hf0 : Tendsto f (𝓝 (s+t,z)) (𝓝 (t,z)) := hf.continuousAt
  have hfc : ContinuousAt (fun u => q32TrajectoryEval h (f u)) (s+t,z) :=
    ht.2.tendsto.comp hf0
  have hg : ContinuousAt g (s+t,z) :=
    ((continuous_fst.sub continuous_const).continuousAt.prodMk hfc)
  have hg0 : Tendsto g (𝓝 (s+t,z)) (𝓝 (s,q32TrajectoryEval h (t,z))) := by
    simpa [ContinuousAt,g,f] using hg
  have hmain : ∀ᶠ u : ℝ × P in 𝓝 (s+t,z),
      u ∈ q32TrajectoryDomain h ∧ q32TrajectoryEval h u = q32TrajectoryEval h (g u) := by
    filter_upwards [hf0.eventually ht.1,hg0.eventually hs.1] with u hu hv
    have hut : t ∈ (q32MaximalTrajectory h u.2).I := hu
    have hlocal := q32_maximalTrajectory_transition h u.2 t hut
    have hd : u.1-t+t ∈ (q32MaximalTrajectory h u.2).I := (hlocal.1 (u.1-t)).mpr hv
    have he := hlocal.2 (u.1-t) hd
    exact ⟨by simpa [q32TrajectoryDomain] using hd,by simpa [g,f,q32TrajectoryEval] using he⟩
  have hcg : ContinuousAt (fun u => q32TrajectoryEval h (g u)) (s+t,z) := by
    have hh := hs.2.tendsto.comp hg0
    have heq : g (s+t,z) = (s,q32TrajectoryEval h (t,z)) := by simp [g,f]
    simpa only [ContinuousAt,heq,Function.comp_def] using hh
  exact ⟨hmain.mono fun _ hu => hu.1,
    hcg.congr (hmain.mono fun _ hu => hu.2.symm)⟩

/-- Local joint stability near zero suffices at every finite time in the
actual lifetime, using the signed recentering law in both directions. -/
theorem q32_all_lifetime_stable
    (hlocal : ∀ z : P, ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set P, IsOpen V ∧ z ∈ V ∧
      ∀ t : ℝ, |t| < δ → ∀ y ∈ V, q32TrajectoryStable h (t,y))
    (z : P) (t : ℝ) (ht : t ∈ (q32MaximalTrajectory h z).I) :
    q32TrajectoryStable h (t,z) := by
  let T := q32MaximalTrajectory h z
  let I := T.I
  let S (r : I) : Prop := q32TrajectoryStable h (r,z)
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp T.interval.isPreconnected
  have hc : Continuous (fun r : I => T.path r) := T.continuous_path.restrict
  have hconst : IsLocallyConstant S := by
    apply ((IsLocallyConstant.tfae S).out 1 0).mp
    intro r
    obtain ⟨δ,hδ,V,hV,hrV,hs⟩ := hlocal (T.path r)
    have hnear : ∀ᶠ u : I in 𝓝 r, |u.val-r.val| < δ :=
      ((continuous_subtype_val.sub continuous_const).abs).continuousAt.eventually_lt
        continuousAt_const (by simpa)
    have hVnear : ∀ᶠ u : I in 𝓝 r, T.path u ∈ V :=
      hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hrV)
    filter_upwards [hnear,hVnear] with u hu huV
    apply propext
    constructor
    · intro hsu
      have hδ' : |r.val-u.val| < δ := by rwa [abs_sub_comm]
      have h2 : q32TrajectoryStable h (r.val-u.val,q32TrajectoryEval h (u.val,z)) :=
        hs _ hδ' _ huV
      simpa [S] using q32_trajectoryStable_comp h (r.val-u.val) u.val z hsu h2
    · intro hsr
      have h2 : q32TrajectoryStable h (u.val-r.val,q32TrajectoryEval h (r.val,z)) :=
        hs _ hu _ hrV
      simpa [S] using q32_trajectoryStable_comp h (u.val-r.val) r.val z hsr h2
  let o : I := ⟨0,T.zero_I⟩
  have hzero : S o := by
    obtain ⟨δ,hδ,V,hV,hz,hs⟩ := hlocal z
    exact hs 0 (by simpa) z hz
  have heq := hconst.apply_eq_of_preconnectedSpace (⟨t,ht⟩ : I) o
  exact heq.mpr hzero

theorem q32_trajectory_open_continuous
    (hlocal : ∀ z : P, ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set P, IsOpen V ∧ z ∈ V ∧
      ∀ t : ℝ, |t| < δ → ∀ y ∈ V, q32TrajectoryStable h (t,y)) :
    IsOpen (q32TrajectoryDomain h) ∧
      ContinuousOn (q32TrajectoryEval h) (q32TrajectoryDomain h) := by
  have hst (u : ℝ × P) (hu : u ∈ q32TrajectoryDomain h) : q32TrajectoryStable h u :=
    q32_all_lifetime_stable h hlocal u.2 u.1 hu
  exact ⟨isOpen_iff_mem_nhds.mpr fun u hu => (hst u hu).1,
    fun u hu => (hst u hu).2.continuousWithinAt⟩

#print axioms q32_trajectoryStable_comp
#print axioms q32_all_lifetime_stable
#print axioms q32_trajectory_open_continuous
end Q32.FlatSurface
