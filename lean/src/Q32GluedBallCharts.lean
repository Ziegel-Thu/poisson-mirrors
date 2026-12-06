import Q32HalfBallMixedDistance

noncomputable section
open Classical Set
namespace Q32Legacy

/-- A two-piece gluing principle stated on the types of the actual
restricted balls. Both same-side and mixed distances are checked. -/
theorem q32_piecewise_isometryEquiv {X D C : Type*} [MetricSpace D] [MetricSpace C]
    (L R : X → D) (f g : X → C)
    (hL : Function.Injective L) (hR : Function.Injective R)
    (hD : ∀ x : D, (∃ a, L a = x) ∨ (∃ a, R a = x))
    (hC : ∀ x : C, (∃ a, f a = x) ∨ (∃ a, g a = x))
    (hmatch : ∀ x y, L x = R y → f x = g y)
    (hLL : ∀ x y, dist (L x) (L y) = dist (f x) (f y))
    (hRR : ∀ x y, dist (R x) (R y) = dist (g x) (g y))
    (hLR : ∀ x y, dist (L x) (R y) = dist (f x) (g y)) :
    ∃ F : D ≃ᵢ C, (∀ x, F (L x) = f x) ∧ ∀ x, F (R x) = g x := by
  let F (z : D) : C := if h : ∃ x, L x = z then f h.choose
    else g ((hD z).resolve_left h).choose
  have hFL (x : X) : F (L x) = f x := by
    have h : ∃ y, L y = L x := ⟨x,rfl⟩
    have hx := hL h.choose_spec
    simp only [F,dif_pos h,hx]
  have hFR (x : X) : F (R x) = g x := by
    by_cases h : ∃ y, L y = R x
    · simpa only [F,dif_pos h] using hmatch _ _ h.choose_spec
    · have hx := hR ((hD (R x)).resolve_left h).choose_spec
      simp only [F,dif_neg h,hx]
  have hIso : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    rcases hD x with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases hD y with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [hFL,hFL,hLL]
    · rw [hFL,hFR,hLR]
    · rw [hFR,hFL,dist_comm (g a),dist_comm (R a),hLR]
    · rw [hFR,hFR,hRR]
  have hsur : Function.Surjective F := by
    intro x
    rcases hC x with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact ⟨L a,hFL a⟩
    · exact ⟨R a,hFR a⟩
  exact ⟨⟨Equiv.ofBijective F ⟨hIso.injective,hsur⟩,hIso⟩,hFL,hFR⟩

variable (E : MirrorEnvironment) [Finite E.Index] [Nonempty E.Index] [Fact (GeneralPosition E)]
    (q : Plane) [Fact (IsOpen (vacantComponent E q))] [Fact (IsConnected (vacantComponent E q))]

set_option hygiene false in
local notation "T" => IntrinsicCompletion (vacantComponent E q)

theorem q32_actual_doubleConeBall_of_halfBall
    {β R r : ℝ} (hβ : 0 < β) [Fact (0 < 2*β)]
    (p : T) (hp : p ∈ intrinsicCompletionBoundary (vacantComponent E q))
    (hR : 0 < R) (hr : 0 < r) (hRr : 2*r ≤ R)
    (f : Metric.ball p R ≃ᵢ Q32ConeClosedHalfBall β R)
    (hcenter : (f ⟨p,Metric.mem_ball_self hR⟩).val = coneRawVertex (2*β))
    (hbank : ∀ u : Metric.ball p R,
      u.val ∈ intrinsicCompletionBoundary (vacantComponent E q) ↔ (f u).val ∈ q32ConeBanks β) :
    ∃ g : Metric.ball (mirrorDoubleLeft E q p) r ≃ᵢ
        {z : ConeRaw (2*β) // (coneRawRadius z : ℝ) < r},
      (g ⟨mirrorDoubleLeft E q p,Metric.mem_ball_self hr⟩).val = coneRawVertex (2*β) := by
  let D := Metric.ball (mirrorDoubleLeft E q p) r
  let C := {z : ConeRaw (2*β) // (coneRawRadius z : ℝ) < r}
  let A := Metric.ball p r
  have hle : r ≤ R := by linarith
  let extBall (x : A) : Metric.ball p R := ⟨x.val,Metric.ball_subset_ball hle x.property⟩
  let f₀ (x : A) : ConeRaw (2*β) := (f (extBall x)).val
  have hrad (x : A) : (coneRawRadius (f₀ x) : ℝ) = dist x.val p :=
    q32_halfBall_radius_eq_centerDistance hR f hcenter (extBall x)
  let fL (x : A) : C := ⟨f₀ x, (hrad x).trans_lt x.property⟩
  let fR (x : A) : C := ⟨q32_coneReflection (f₀ x),by
    rw [q32_coneReflection_radius,hrad]; exact x.property⟩
  have hglue : mirrorDoubleLeft E q p = mirrorDoubleRight E q p :=
    mirrorDouble_glue_boundary E q ⟨p,hp⟩
  have hl (x : T) : mirrorDoubleLeft E q x ∈ D ↔ x ∈ A := by
    change dist (mirrorDoubleLeft E q x) (mirrorDoubleLeft E q p) < r ↔ dist x p < r
    rw [(mirrorDoubleLeft_isometry E q).dist_eq]
  have hg (x : T) : mirrorDoubleRight E q x ∈ D ↔ x ∈ A := by
    change dist (mirrorDoubleRight E q x) (mirrorDoubleLeft E q p) < r ↔ dist x p < r
    rw [hglue,(mirrorDoubleRight_isometry E q).dist_eq]
  let L (x : A) : D := ⟨mirrorDoubleLeft E q x.val,(hl x.val).mpr x.property⟩
  let Rg (x : A) : D := ⟨mirrorDoubleRight E q x.val,(hg x.val).mpr x.property⟩
  have hL : Function.Injective L := fun _ _ he =>
    Subtype.ext ((mirrorDoubleLeft_isometry E q).injective (congrArg Subtype.val he))
  have hRg : Function.Injective Rg := fun _ _ he =>
    Subtype.ext ((mirrorDoubleRight_isometry E q).injective (congrArg Subtype.val he))
  have hD (z : D) : (∃ x, L x = z) ∨ (∃ x, Rg x = z) := by
    have hz : z.val ∈ range (mirrorDoubleLeft E q) ∪ range (mirrorDoubleRight E q) := by
      rw [mirrorDouble_cover E q]; trivial
    rcases hz with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact Or.inl ⟨⟨x,(hl x).mp (hx.symm ▸ z.property)⟩,Subtype.ext hx⟩
    · exact Or.inr ⟨⟨x,(hg x).mp (hx.symm ▸ z.property)⟩,Subtype.ext hx⟩
  have hLsur (z : C) (hz : z.val ∈ coneWedgeSet β) : ∃ x, fL x = z := by
    let u : Q32ConeClosedHalfBall β R := ⟨z.val,hz,z.property.trans_le hle⟩
    let x := f.symm u
    have he : f x = u := f.apply_symm_apply _
    have hrad' := q32_halfBall_radius_eq_centerDistance hR f hcenter x
    rw [he] at hrad'
    have hx : x.val ∈ A := hrad'.symm.trans_lt z.property
    refine ⟨⟨x.val,hx⟩,Subtype.ext ?_⟩
    change (f x).val = u.val
    exact congrArg Subtype.val he
  have hC (z : C) : (∃ x, fL x = z) ∨ (∃ x, fR x = z) := by
    have hz : z.val ∈ coneWedgeSet β ∪ q32_coneReflection '' coneWedgeSet β := by
      rw [q32_coneWedge_union_reflection β hβ]; trivial
    rcases hz with hz | ⟨w,hw,he⟩
    · exact Or.inl (hLsur z hz)
    · have hw' : (coneRawRadius w : ℝ) < r := by
        rw [← q32_coneReflection_radius (a := 2*β) w,he]
        exact z.property
      obtain ⟨x,hx⟩ := hLsur ⟨w,hw'⟩ hw
      refine Or.inr ⟨x,Subtype.ext ?_⟩
      change q32_coneReflection (fL x).val = z.val
      rw [hx]
      exact he
  have hmatch (x y : A) (h : L x = Rg y) : fL x = fR y := by
    have hh := (mirrorDoubleLeft_eq_right_iff E q x.val y.val).mp (congrArg Subtype.val h)
    have hxy : x = y := Subtype.ext hh.1
    subst y
    exact Subtype.ext (q32_coneReflection_bank_fixed β ((hbank (extBall x)).mp hh.2)).symm
  have hLL (x y : A) : dist (L x) (L y) = dist (fL x) (fL y) := by
    change dist (mirrorDoubleLeft E q x.val) (mirrorDoubleLeft E q y.val) =
      dist (f (extBall x)) (f (extBall y))
    rw [(mirrorDoubleLeft_isometry E q).dist_eq,f.isometry.dist_eq]
    rfl
  have hRR (x y : A) : dist (Rg x) (Rg y) = dist (fR x) (fR y) := by
    change dist (mirrorDoubleRight E q x.val) (mirrorDoubleRight E q y.val) =
      dist (q32_coneReflection (f₀ x)) (q32_coneReflection (f₀ y))
    rw [(mirrorDoubleRight_isometry E q).dist_eq,q32_coneReflection_isometry.dist_eq]
    exact (f.isometry.dist_eq (extBall x) (extBall y)).symm
  have hLR (x y : A) : dist (L x) (Rg y) = dist (fL x) (fR y) := by
    change dist (mirrorDoubleLeft E q x.val) (mirrorDoubleRight E q y.val) =
      dist (f₀ x) (q32_coneReflection (f₀ y))
    rw [mirrorDouble_cross_dist]
    exact q32_halfBall_mixed_inf _ hβ hR hRr f hcenter hbank x.val y.val x.property y.property
  obtain ⟨F,hFL,_⟩ := q32_piecewise_isometryEquiv L Rg fL fR hL hRg hD hC hmatch hLL hRR hLR
  refine ⟨F,?_⟩
  change (F (L ⟨p,Metric.mem_ball_self hr⟩)).val = _
  rw [hFL]
  exact hcenter

#print axioms q32_piecewise_isometryEquiv
#print axioms q32_actual_doubleConeBall_of_halfBall
end Q32Legacy
