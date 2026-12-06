import Q32ConvexHalfBall

noncomputable section
open Set Topology Filter
open scoped Topology NNReal
namespace Q32Legacy

private theorem q32_polar_is_open_angle (β : ℝ) (hβ : 0 < β) (hπ : β ≤ Real.pi)
    (r : ℝ≥0) (θ : ℝ) (hθ : θ ∈ Icc 0 β) :
    coneSectorPolar r θ ∈ conePlaneSector 0 β ↔ 0 < r ∧ θ ∈ Ioo 0 β := by
  constructor
  · rintro ⟨s,hs,φ,hφ,hp⟩
    letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
    have hwidth : β - 0 ≤ (2*β)/2 := by linarith
    have hπ' : β - 0 ≤ Real.pi := by simpa using hπ
    have hφ' : φ ∈ Icc 0 β := Ioo_subset_Icc_self hφ
    let z : coneClosedPlaneSector 0 β := ⟨coneSectorPolar r θ,⟨r,θ,hθ,rfl⟩⟩
    let w : coneClosedPlaneSector 0 β := ⟨coneSectorPolar s φ,⟨s,φ,hφ',rfl⟩⟩
    have hzw : z = w := Subtype.ext hp
    have heq : coneRawMk (2*β) r (θ : AddCircle (2*β)) =
        coneRawMk (2*β) s (φ : AddCircle (2*β)) := by
      have h := congrArg (coneClosedPlaneSectorToCone (a := 2*β) 0 β) hzw
      change coneClosedPlaneSectorToCone (a := 2*β) 0 β
        ⟨coneSectorPolar r θ,⟨r,θ,hθ,rfl⟩⟩ =
          coneClosedPlaneSectorToCone (a := 2*β) 0 β
            ⟨coneSectorPolar s φ,⟨s,φ,hφ',rfl⟩⟩ at h
      rwa [coneClosedPlaneSectorToCone_polar hwidth hπ' r hθ,
        coneClosedPlaneSectorToCone_polar hwidth hπ' s hφ'] at h
    obtain ⟨hrs,hang⟩ := (coneWedgeMk_eq_iff β hβ r s θ φ hθ hφ').mp heq
    subst s
    rcases hang with h0 | he
    · exact (hs.ne' h0).elim
    · exact ⟨hs,he.symm ▸ hφ⟩
  · rintro ⟨hr,hθo⟩
    exact ⟨r,hr,θ,hθo,rfl⟩

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

/-- Actual crossing half-balls in the intrinsic completion. Each
different sector is handled at its own lifted vertex. -/
theorem q32_actual_crossing_halfModels : Q32ExactCrossingHalfModels E q := by
  intro i j hij p hpi hpj ξ hξ
  obtain ⟨R,hR,g,h,hg,hh,hgl,hhl,hline,hmirrors,hfib,_⟩ :=
    E.exists_crossing_fiber Fact.out i j hij p hpi hpj q
  obtain ⟨a,b,hmeet,hSU,hlim⟩ := (hfib ξ).mp hξ
  let U := vacantComponent E q
  let S := crossingSector g h p R a b
  have hSnon : S.Nonempty := hmeet.mono inter_subset_left
  have hSball : S ⊆ Metric.ball p R := fun _ hw => hw.1.1
  have hSconv : Convex ℝ S := q32_crossingSector_convex g h p R a b
  have hcut : E.vacant ∩ Metric.ball p R =
      Metric.ball p R \ (g.apply '' {w : ℂ | w.im = 0} ∪
        h.apply '' {w : ℂ | w.im = 0}) := by
    rw [hgl,hhl]
    ext y
    by_cases hy : y ∈ Metric.ball p R
    · have heq : y ∈ E.mirrors ↔ y ∈ (E.mirror i).supportingLine ∪ (E.mirror j).supportingLine := by
        constructor
        · intro hm
          have hm' : y ∈ E.mirrors ∩ Metric.ball p R := ⟨hm,hy⟩
          rw [hmirrors] at hm'
          exact hm'.1
        · intro hm
          have hm' : y ∈ ((E.mirror i).supportingLine ∪ (E.mirror j).supportingLine) ∩
              Metric.ball p R := ⟨hm,hy⟩
          rw [← hmirrors] at hm'
          exact hm'.1
      simp [MirrorEnvironment.vacant,hy,heq]
    · simp [hy]
  have hcc (x : ℂ) (hx : x ∈ S) : connectedComponentIn (U ∩ Metric.ball p R) x = S := by
    apply Subset.antisymm
    · calc
        _ ⊆ connectedComponentIn (E.vacant ∩ Metric.ball p R) x :=
          connectedComponentIn_mono x (inter_subset_inter_left _ (vacantComponent_subset E q))
        _ = S := by rw [hcut]; exact q32_crossingSector_component_of_cut g h p R a b x hx
    · exact hSconv.isPreconnected.subset_connectedComponentIn hx (fun _ hw => ⟨hSU hw,hSball hw⟩)
  have hp : p ∈ closure S := by
    obtain ⟨x,hx,ht,_,_⟩ := hlim
    exact mem_closure_of_tendsto ht (Eventually.of_forall hx)
  have hne : g.apply '' {z : Plane | z.im = 0} ≠ h.apply '' {z : Plane | z.im = 0} := by
    rw [hgl,hhl]
    exact hline
  obtain ⟨β,hβ,hβπ,k,hk,_,hpolar⟩ := crossingSector_polar_model g h p hg hh hne a b
  obtain ⟨hS,hclos⟩ := hpolar R hR
  have hbank (r : ℝ≥0) (θ : ℝ) (hr : (r : ℝ) < R) (hθ : θ ∈ Icc 0 β) :
      k.apply (coneSectorPolar r θ) ∈ U ↔ 0 < r ∧ θ ∈ Ioo 0 β := by
    have hzr : coneSectorPolar r θ ∈ Metric.ball (0:ℂ) R := by
      simpa only [Metric.mem_ball,dist_zero_right,q32_polar_norm] using hr
    have hzcl : k.apply (coneSectorPolar r θ) ∈ closure S := by
      rw [hclos]
      exact ⟨_,⟨Metric.ball_subset_closedBall hzr,⟨r,θ,hθ,rfl⟩⟩,rfl⟩
    have hzb : k.apply (coneSectorPolar r θ) ∈ Metric.ball p R := by
      change dist (k.apply (coneSectorPolar r θ)) p < R
      rw [← hk,k.isometry.dist_eq]
      exact hzr
    have hrel : k.apply (coneSectorPolar r θ) ∈ U ↔ k.apply (coneSectorPolar r θ) ∈ S := by
      constructor
      · intro hzU
        obtain ⟨x,hx⟩ := hSnon
        rw [← hcc x hx] at hzcl ⊢
        exact q32_component_relative_closed ((Fact.out : IsOpen U).inter Metric.isOpen_ball)
          ⟨hSU hx,hSball hx⟩ ⟨hzU,hzb⟩ hzcl
      · intro hx
        exact hSU hx
    have hS' : S = k.apply '' (Metric.ball (0 : Plane) R ∩ conePlaneSector 0 β) := hS
    rw [hrel,hS']
    constructor
    · rintro ⟨w,hw,he⟩
      have hpolar' := k.isometry.injective he
      exact (q32_polar_is_open_angle β hβ hβπ.le r θ hθ).mp (hpolar' ▸ hw.2)
    · intro hz
      exact ⟨_,⟨hzr,(q32_polar_is_open_angle β hβ hβπ.le r θ hθ).mpr hz⟩,rfl⟩
  letI : Fact (0 < 2*β) := ⟨mul_pos two_pos hβ⟩
  obtain ⟨r,hr,F,hF,hBoundary⟩ :=
    q32_convex_sector_halfBall U S p R hR hSconv hSnon hSU hSball hp hcc ξ hlim
      β hβ hβπ.le k hk hclos hbank
  exact ⟨β,hβ,r,hr,F,hF,hBoundary⟩

#print axioms q32_actual_crossing_halfModels
end Q32Legacy
