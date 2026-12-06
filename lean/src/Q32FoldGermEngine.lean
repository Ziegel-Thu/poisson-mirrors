import Q32FoldAffineGaps

noncomputable section
open Classical Set Filter Topology
open scoped NNReal Topology
namespace Q32.Geometry
open Billiard

structure Q32FoldGerms (E : MirrorEnvironment) (z : Phase) (X : ℝ≥0 → Plane) where
  D : ℝ≥0 → Direction
  continuous_X : Continuous X
  initial_position : X 0 = z.1
  initial_direction : D 0 = z.2
  initial_vacant : z.1 ∈ E.vacant
  out_germ : ∀ a, ∀ᶠ t : ℝ≥0 in 𝓝 a, a < t →
    q32FoldProfile X D t = q32FoldProfile X D a
  free_germ : ∀ a, X a ∉ E.mirrors →
    ∀ᶠ t : ℝ≥0 in 𝓝 a, q32FoldProfile X D t = q32FoldProfile X D a
  contact_germ : ∀ a, 0 < a → X a ∈ E.mirrors →
    ∃ (α : Direction) (i : E.Index), OrdinaryContact E (X a) α i ∧
      D a = reflect (E.mirror i).inclination α ∧
      ∀ᶠ t : ℝ≥0 in 𝓝 a, t < a → D t = α

private theorem q32_pick_gap {a : ℝ≥0} {S : Set ℝ≥0} (hS : a ∈ closure S)
    {P : ℝ≥0 → Prop} (hP : ∀ᶠ t in 𝓝 a, P t) :
    ∃ t ∈ S, P t :=
  ((mem_closure_iff_frequently.mp hS).and_eventually hP).exists

private theorem q32_first_future_contact (E : MirrorEnvironment) (X : ℝ≥0 → Plane)
    (hfin : Q32FoldCompactContacts E X) (a : ℝ≥0)
    (hne : ∃ b > a, X b ∈ E.mirrors) :
    ∃ b > a, X b ∈ E.mirrors ∧ ∀ t ∈ Ioo a b, X t ∉ E.mirrors := by
  obtain ⟨B,hB,hBX⟩ := hne
  let S := {t : ℝ≥0 | t ≤ B ∧ X t ∈ E.mirrors} ∩ Ioi a
  have hS : S.Finite := (hfin B).subset inter_subset_left
  let F := hS.toFinset
  have hFS (t : ℝ≥0) : t ∈ F ↔ t ∈ S := hS.mem_toFinset
  have hF : F.Nonempty := ⟨B,(hFS B).mpr ⟨⟨le_rfl,hBX⟩,hB⟩⟩
  let b := F.min' hF
  have hb := (hFS b).mp (F.min'_mem hF)
  refine ⟨b,hb.2,hb.1.2,?_⟩
  intro t ht htx
  have htf : t ∈ F := (hFS t).mpr ⟨⟨ht.2.le.trans hb.1.1,htx⟩,ht.1⟩
  exact (not_le_of_gt ht.2) (F.min'_le t htf)

def q32_foldEngine_of_germs {E : MirrorEnvironment} {z : Phase} {X : ℝ≥0 → Plane}
    (G : Q32FoldGerms E z X) (hfin : Q32FoldCompactContacts E X) : Q32FoldLegEngine E z X where
  live a p := p = (X a,G.D a)
  first := Prod.ext G.initial_position.symm G.initial_direction.symm
  vacant := G.initial_vacant
  next := by
    rintro a p rfl
    have hgap (S : Set ℝ≥0) (haS : a ∈ closure S) (ha' : S ⊆ Ioi a) (hS : IsPreconnected S)
        (hv : ∀ t ∈ S, X t ∉ E.mirrors) :
        ∀ t ∈ S, q32FoldProfile X G.D t = q32FoldProfile X G.D a := by
      apply q32_profile_constant_on_gap X G.D S hS a (fun t ht => G.free_germ t (hv t ht))
      obtain ⟨t,ht,h⟩ := q32_pick_gap haS (G.out_germ a)
      exact ⟨t,ht,h (ha' ht)⟩
    by_cases h : ∃ b > a, X b ∈ E.mirrors
    · obtain ⟨b,hab,hbx,hno⟩ := q32_first_future_contact E X hfin a h
      have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
      have hp := hgap (Ioo a b) (by rw [hcl]; exact ⟨le_rfl,hab.le⟩)
        Ioo_subset_Ioi_self isPreconnected_Ioo hno
      have hseg (t : ℝ≥0) (hat : a ≤ t) (htb : t ≤ b) :
          X t = ray (X a,G.D a) ((t : ℝ)-(a : ℝ)) :=
        q32_ray_agreement_closure X G.D G.continuous_X a (Ioo a b) hp t (by
          rw [hcl]; exact ⟨hat,htb⟩)
      obtain ⟨α,i,hOrd,hRefl,hα⟩ := G.contact_germ b ((show 0 ≤ a from zero_le).trans_lt hab) hbx
      have hbcl : b ∈ closure (Ioo a b) := by rw [hcl]; exact ⟨hab.le,le_rfl⟩
      obtain ⟨t,ht,hαt⟩ := q32_pick_gap hbcl hα
      have hαa : G.D a = α := (congrArg Prod.fst (hp t ht)).symm.trans (hαt ht.2)
      have hfirst : FirstContact E (X a,G.D a) ((b : ℝ)-(a : ℝ)) := by
        refine ⟨sub_pos.mpr (NNReal.coe_lt_coe.mpr hab),?_,?_⟩
        · rw [← hseg b hab.le le_rfl]; exact hbx
        · intro u hu hub
          let t : ℝ≥0 := ⟨(a : ℝ) + u,by positivity⟩
          have hat : a < t := by exact_mod_cast (show (a : ℝ) < (t : ℝ) from by change (a : ℝ) < (a : ℝ) + u; linarith)
          have htb : t < b := by exact_mod_cast (show (t : ℝ) < (b : ℝ) from by change (a : ℝ) + u < (b : ℝ); linarith)
          have he : (t : ℝ) - (a : ℝ) = u := by change ((a : ℝ) + u) - (a : ℝ) = u; ring
          simpa only [hseg t hat.le htb.le,he] using hno t ⟨hat,htb⟩
      refine Or.inr ⟨b,(X b,G.D b),i,hab,rfl,⟨hfirst,?_,?_⟩,hbx,hseg⟩
      · rwa [← hseg b hab.le le_rfl,hαa]
      · rw [← hseg b hab.le le_rfl,hRefl,hαa]
    · have hclosed : closure (Ioi a) = Ici a := closure_Ioi a
      have hp := hgap (Ioi a) (by rw [hclosed]; exact mem_Ici.mpr le_rfl) Subset.rfl isPreconnected_Ioi
        (fun t ht htx => h ⟨t,ht,htx⟩)
      have hforever (t : ℝ≥0) (ht : a ≤ t) :
          X t = ray (X a,G.D a) ((t : ℝ)-(a : ℝ)) :=
        q32_ray_agreement_closure X G.D G.continuous_X a (Ioi a) hp _ (by rwa [hclosed])
      refine Or.inl ⟨?_,hforever⟩
      intro u hu
      let t : ℝ≥0 := ⟨(a : ℝ)+u, by positivity⟩
      have ht : a < t := by exact_mod_cast (show (a : ℝ) < (t : ℝ) from by change (a : ℝ) < (a : ℝ) + u; linarith)
      have he : (t : ℝ) - (a : ℝ) = u := by change ((a : ℝ) + u) - (a : ℝ) = u; ring
      rw [← he,← hforever t ht.le]
      exact fun htx => h ⟨t,ht,htx⟩

theorem q32_globalTrace_of_foldGerms {E : MirrorEnvironment} {z : Phase} {X : ℝ≥0 → Plane}
    (G : Q32FoldGerms E z X) (hfin : Q32FoldCompactContacts E X) : GlobalTrace E z X :=
  q32_globalTrace_of_legEngine (q32_foldEngine_of_germs G hfin) hfin

#print axioms q32_globalTrace_of_foldGerms
end Q32.Geometry
