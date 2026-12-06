import FoundationConeMetric
import Q32Mathlib

/-! Narrow positive-radius sectors for the already installed raw cone metric.
No intrinsic length or full cone-surface claim is made here. -/

noncomputable section
open scoped NNReal
open Set
namespace Q32Legacy

/-- The true Euclidean polar point. -/
def coneSectorPolar (r : ℝ≥0) (θ : ℝ) : ℂ :=
  ⟨(r : ℝ) * Real.cos θ, (r : ℝ) * Real.sin θ⟩

theorem coneSectorPolar_eq_exp (r : ℝ≥0) (θ : ℝ) :
    coneSectorPolar r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [coneSectorPolar, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]

def coneSector (a l u : ℝ) : Set (ConeRaw a) :=
  {x | ∃ r : ℝ≥0, 0 < r ∧ ∃ θ : ℝ, θ ∈ Set.Ioo l u ∧
    x = coneRawMk a r (θ : AddCircle a)}

def conePlaneSector (l u : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ≥0, 0 < r ∧ ∃ θ : ℝ, θ ∈ Set.Ioo l u ∧
    z = coneSectorPolar r θ}

/-- In an interval of width less than half the period, the genuine circle distance
is precisely the ordinary absolute angular difference. -/
theorem coneSector_angle_dist_eq {a : ℝ} [Fact (0 < a)]
    {l u θ φ : ℝ} (hw : u-l < a/2)
    (hθ : θ ∈ Set.Ioo l u) (hφ : φ ∈ Set.Ioo l u) :
    dist (θ : AddCircle a) (φ : AddCircle a) = |θ-φ| := by
  have habs : |θ-φ| ≤ |a| / 2 := by
    rw [abs_of_pos (Fact.out : 0 < a), abs_le]
    constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (AddCircle.norm_coe_eq_abs_iff a (ne_of_gt (Fact.out : 0 < a))).2 habs

theorem coneSectorPolar_norm_sub (r s : ℝ≥0) (θ φ : ℝ) :
    ‖coneSectorPolar r θ - coneSectorPolar s φ‖ = coneCosineLength r s (θ - φ) := by
  rw [← Real.sqrt_sq (norm_nonneg (coneSectorPolar r θ - coneSectorPolar s φ)),
    Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, coneSectorPolar,
    coneCosineLength, Real.cos_sub]
  linear_combination (r : ℝ)^2 * (Real.cos_sq_add_sin_sq θ) +
    (s : ℝ)^2 * (Real.cos_sq_add_sin_sq φ)

/-- The distance is the actual installed cone distance, not a parameter product distance. -/
theorem coneSector_polar_dist_eq {a : ℝ} [Fact (0 < a)]
    {l u : ℝ} (hw : u-l < min (a/2) Real.pi)
    (r s : ℝ≥0) {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo l u) (hφ : φ ∈ Set.Ioo l u) :
    dist (coneRawMk a r (θ : AddCircle a)) (coneRawMk a s (φ : AddCircle a)) =
      dist (coneSectorPolar r θ) (coneSectorPolar s φ) := by
  have hwidtha : u-l < a/2 := lt_of_lt_of_le hw (min_le_left _ _)
  have hwidthpi : u-l < Real.pi := lt_of_lt_of_le hw (min_le_right _ _)
  have habs : |θ-φ| ≤ Real.pi := by
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2]
  rw [coneRaw_dist_eq, coneRawDist_mk, coneSector_angle_dist_eq hwidtha hθ hφ,
    min_eq_right habs, dist_eq_norm, coneSectorPolar_norm_sub]
  simp only [coneCosineLength, Real.cos_abs]

/-- A set is open in the actual cone metric when its full parameter preimage
is open. This proves the quotient-topology implication rather than assuming it:
locally bound the radius and use a compact parameter disk. -/
theorem coneRaw_isOpen_of_preimage {a : ℝ} [Fact (0 < a)]
    (S : Set (ConeRaw a))
    (hS : IsOpen ((fun p : ℝ≥0 × AddCircle a => coneRawMk a p.1 p.2) ⁻¹' S)) :
    IsOpen S := by
  classical
  let f : ℝ≥0 × AddCircle a → ConeRaw a := fun p => coneRawMk a p.1 p.2
  let C : Set (ℝ≥0 × AddCircle a) := (f ⁻¹' S)ᶜ
  have hC : IsClosed C := hS.isClosed_compl
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let R : ℝ≥0 := coneRawRadius x + 1
  let K := (Set.Icc (0 : ℝ≥0) R ×ˢ (Set.univ : Set (AddCircle a))) ∩ C
  have hK : IsCompact K := (coneRaw_compact_parameterDisk a R).inter_right hC
  have himage : IsClosed (f '' K) := (hK.image coneRawMk_continuous).isClosed
  let V : Set (ConeRaw a) := {y | coneRawRadius y < R} ∩ (f '' K)ᶜ
  refine ⟨V, ?_, ?_, ?_⟩
  · intro y hy
    by_contra hyS
    obtain ⟨p, rfl⟩ := Quotient.exists_rep y
    have hpR : p.1 ≤ R := le_of_lt hy.1
    have hp : p ∈ K := ⟨⟨⟨bot_le, hpR⟩, trivial⟩, hyS⟩
    exact hy.2 ⟨p, hp, rfl⟩
  · exact (isOpen_lt coneRawRadius_continuous continuous_const).inter himage.isOpen_compl
  · refine ⟨?_, ?_⟩
    · dsimp [R]
      exact lt_add_of_pos_right _ zero_lt_one
    · rintro ⟨p, hp, hpx⟩
      apply hp.2
      change f p ∈ S
      rwa [hpx]

/-- Positive-radius sectors are genuinely open for the installed cone metric. -/
theorem coneSector_isOpen {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    IsOpen (coneSector a l u) := by
  apply coneRaw_isOpen_of_preimage
  let A : Set (AddCircle a) := (fun θ : ℝ => (θ : AddCircle a)) '' Set.Ioo l u
  have hA : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have heq : (fun p : ℝ≥0 × AddCircle a => coneRawMk a p.1 p.2) ⁻¹'
      coneSector a l u = {p | 0 < p.1} ∩ Prod.snd ⁻¹' A := by
    ext ⟨r, α⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, hs, θ, hθ, heq⟩
      have h := (coneRawMk_eq_iff r s α (θ : AddCircle a)).mp heq
      have hr : 0 < r := h.1 ▸ hs
      refine ⟨hr, θ, hθ, ?_⟩
      exact (h.2.resolve_left (ne_of_gt hr)).symm
    · rintro ⟨hr, θ, hθ, hα⟩
      refine ⟨r, hr, θ, hθ, ?_⟩
      exact (coneRawMk_eq_iff r r α (θ : AddCircle a)).2 ⟨rfl, Or.inr hα.symm⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_fst).inter (hA.preimage continuous_snd)

/-- The explicit polar point is the inverse of mathlib's polar coordinate chart. -/
theorem coneSectorPolar_eq_polarCoord (r : ℝ≥0) (θ : ℝ) :
    coneSectorPolar r θ = Complex.polarCoord.symm ((r : ℝ), θ) := by
  apply Complex.ext <;> simp [coneSectorPolar, Complex.polarCoord_symm_apply,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]

theorem coneSectorPolar_rotate (r : ℝ≥0) (θ c : ℝ) :
    Complex.exp ((c : ℂ) * Complex.I) * coneSectorPolar r θ = coneSectorPolar r (θ+c) := by
  rw [coneSectorPolar_eq_exp, coneSectorPolar_eq_exp]
  have h : ((↑(θ+c) : ℂ) * Complex.I) =
      (c : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add]
  ring

/-- An unrotated sector strictly inside the principal angular branch is open. -/
theorem conePlaneSector_isOpen_principal {l u : ℝ}
    (hl : -Real.pi ≤ l) (hu : u ≤ Real.pi) : IsOpen (conePlaneSector l u) := by
  let P : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioo l u
  have hP : IsOpen P := isOpen_Ioi.prod isOpen_Ioo
  have hsub : P ⊆ Complex.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    rw [Complex.polarCoord_target]
    exact ⟨hr, lt_of_le_of_lt hl hθ.1, lt_of_lt_of_le hθ.2 hu⟩
  have heq : conePlaneSector l u = Complex.polarCoord.symm '' P := by
    ext z
    constructor
    · rintro ⟨r, hr, θ, hθ, rfl⟩
      refine ⟨((r : ℝ), θ), ⟨?_, hθ⟩, ?_⟩
      · exact_mod_cast hr
      · exact (coneSectorPolar_eq_polarCoord r θ).symm
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      change 0 < r at hr
      let rr : ℝ≥0 := Real.toNNReal r
      have hrr : (rr : ℝ) = r := Real.coe_toNNReal r hr.le
      refine ⟨rr, ?_, θ, hθ, ?_⟩
      · apply NNReal.coe_pos.mp
        rwa [hrr]
      · rw [coneSectorPolar_eq_polarCoord, hrr]
  rw [heq]
  exact Complex.polarCoord.isOpen_image_symm_of_subset_target hP hsub

/-- Rotate an arbitrary width-<π interval into the principal branch. -/
theorem conePlaneSector_isOpen (l u : ℝ) (hlt : l < u)
    (hw : u-l < Real.pi) : IsOpen (conePlaneSector l u) := by
  let c : ℝ := (l+u)/2
  have hl : -Real.pi ≤ l-c := by dsimp [c]; linarith [Real.pi_pos]
  have hu : u-c ≤ Real.pi := by dsimp [c]; linarith [Real.pi_pos]
  have hbase := conePlaneSector_isOpen_principal hl hu
  let e : ℂ := Complex.exp ((c : ℂ) * Complex.I)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hopen : IsOpen ((fun z : ℂ => e*z) '' conePlaneSector (l-c) (u-c)) :=
    (Homeomorph.mulLeft₀ e he).isOpenMap _ hbase
  have hset : conePlaneSector l u =
      (fun z : ℂ => e*z) '' conePlaneSector (l-c) (u-c) := by
    ext z
    constructor
    · rintro ⟨r, hr, θ, hθ, rfl⟩
      refine ⟨coneSectorPolar r (θ-c), ⟨r, hr, θ-c, ?_, rfl⟩, ?_⟩
      · constructor <;> linarith [hθ.1, hθ.2]
      · change Complex.exp ((c : ℂ) * Complex.I) * coneSectorPolar r (θ-c) = _
        rw [coneSectorPolar_rotate, sub_add_cancel]
    · rintro ⟨z, ⟨r, hr, θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, θ+c, ?_, ?_⟩
      · constructor <;> linarith [hθ.1, hθ.2]
      · exact coneSectorPolar_rotate r θ c
  rw [hset]
  exact hopen

/-- A witness-selected polar map; the next lemma proves independence of the choice. -/
noncomputable def coneSectorMap {a : ℝ} (l u : ℝ) :
    coneSector a l u → conePlaneSector l u := by
  intro x
  let r := Classical.choose x.property
  have hr := Classical.choose_spec x.property
  let θ := Classical.choose hr.2
  have hθ := Classical.choose_spec hr.2
  exact ⟨coneSectorPolar r θ, ⟨r, hr.1, θ, hθ.1, rfl⟩⟩

theorem coneSectorMap_witness {a : ℝ} {l u : ℝ} (x : coneSector a l u) :
    ∃ (r : ℝ≥0) (θ : ℝ), 0 < r ∧ θ ∈ Set.Ioo l u ∧
      (x : ConeRaw a) = coneRawMk a r (θ : AddCircle a) ∧
      (coneSectorMap l u x : ℂ) = coneSectorPolar r θ := by
  let r := Classical.choose x.property
  have hr := Classical.choose_spec x.property
  let θ := Classical.choose hr.2
  have hθ := Classical.choose_spec hr.2
  exact ⟨r, θ, hr.1, hθ.1, hθ.2, rfl⟩

theorem coneSectorMap_isometry {a : ℝ} [Fact (0 < a)] {l u : ℝ}
    (hw : u-l < min (a/2) Real.pi) : Isometry (@coneSectorMap a l u) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨r, θ, hr, hθ, hxr, hxp⟩ := coneSectorMap_witness x
  obtain ⟨s, φ, hs, hφ, hys, hyp⟩ := coneSectorMap_witness y
  change dist (coneSectorMap l u x : ℂ) (coneSectorMap l u y : ℂ) =
    dist (x : ConeRaw a) (y : ConeRaw a)
  rw [hxr, hys, hxp, hyp]
  exact (coneSector_polar_dist_eq hw r s hθ hφ).symm

theorem coneSectorMap_apply_mk {a : ℝ} [Fact (0 < a)] {l u : ℝ}
    (hw : u-l < min (a/2) Real.pi) (r : ℝ≥0) (hr : 0 < r)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo l u)
    (hx : coneRawMk a r (θ : AddCircle a) ∈ coneSector a l u) :
    (coneSectorMap l u ⟨coneRawMk a r (θ : AddCircle a), hx⟩ : ℂ) =
      coneSectorPolar r θ := by
  obtain ⟨s, φ, hs, hφ, heq, hp⟩ :=
    coneSectorMap_witness (⟨coneRawMk a r (θ : AddCircle a), hx⟩ : coneSector a l u)
  rw [hp]
  apply dist_eq_zero.mp
  rw [← coneSector_polar_dist_eq hw s r hφ hθ, ← heq, dist_self]

theorem coneSectorMap_surjective {a : ℝ} [Fact (0 < a)] {l u : ℝ}
    (hw : u-l < min (a/2) Real.pi) : Function.Surjective (@coneSectorMap a l u) := by
  intro z
  obtain ⟨r, hr, θ, hθ, hz⟩ := z.property
  let x : coneSector a l u := ⟨coneRawMk a r (θ : AddCircle a), ⟨r, hr, θ, hθ, rfl⟩⟩
  refine ⟨x, Subtype.ext ?_⟩
  change (coneSectorMap l u x : ℂ) = (z : ℂ)
  rw [coneSectorMap_apply_mk hw r hr hθ]
  exact hz.symm

/-- Isometry of the actual cone and planar sector subtypes. -/
noncomputable def coneSectorIsometryEquiv {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    (coneSector a l u) ≃ᵢ (conePlaneSector l u) :=
  ⟨Equiv.ofBijective (coneSectorMap l u)
    ⟨(coneSectorMap_isometry hw).injective, coneSectorMap_surjective hw⟩,
    coneSectorMap_isometry hw⟩

theorem coneSector_nonempty {a : ℝ} (l u : ℝ) (hlt : l < u) :
    Nonempty (coneSector a l u) := by
  let θ : ℝ := (l+u)/2
  have hθ : θ ∈ Set.Ioo l u := by dsimp [θ]; constructor <;> linarith
  exact ⟨⟨coneRawMk a 1 (θ : AddCircle a), ⟨1, zero_lt_one, θ, hθ, rfl⟩⟩⟩

theorem conePlaneSector_nonempty (l u : ℝ) (hlt : l < u) :
    Nonempty (conePlaneSector l u) := by
  let θ : ℝ := (l+u)/2
  have hθ : θ ∈ Set.Ioo l u := by dsimp [θ]; constructor <;> linarith
  exact ⟨⟨coneSectorPolar 1 θ, ⟨1, zero_lt_one, θ, hθ, rfl⟩⟩⟩

/-- The source and target are exactly the sectors; all openness is proved above. -/
noncomputable def coneSectorLocalModel {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    OpenPartialHomeomorph (ConeRaw a) ℂ := by
  let S : TopologicalSpace.Opens (ConeRaw a) := ⟨coneSector a l u, coneSector_isOpen l u hlt hw⟩
  let T : TopologicalSpace.Opens ℂ := ⟨conePlaneSector l u,
    conePlaneSector_isOpen l u hlt (lt_of_lt_of_le hw (min_le_right _ _))⟩
  have hS : Nonempty S := coneSector_nonempty l u hlt
  have hT : Nonempty T := conePlaneSector_nonempty l u hlt
  let A := (S.openPartialHomeomorphSubtypeCoe hS).symm
  let B := (coneSectorIsometryEquiv l u hlt hw).toHomeomorph.toOpenPartialHomeomorph
  let C := T.openPartialHomeomorphSubtypeCoe hT
  exact (A.trans' B rfl).trans' C rfl

@[simp] theorem coneSectorLocalModel_source {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    (coneSectorLocalModel l u hlt hw).source = coneSector a l u := by
  simp [coneSectorLocalModel, OpenPartialHomeomorph.trans'_source]

@[simp] theorem coneSectorLocalModel_target {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    (coneSectorLocalModel (a := a) l u hlt hw).target = conePlaneSector l u := by
  simp [coneSectorLocalModel, OpenPartialHomeomorph.trans'_target]

theorem coneSectorLocalModel_apply_subtype {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    (x : coneSector a l u) :
    coneSectorLocalModel l u hlt hw x = (coneSectorIsometryEquiv l u hlt hw x : ℂ) := by
  let S : TopologicalSpace.Opens (ConeRaw a) := ⟨coneSector a l u, coneSector_isOpen l u hlt hw⟩
  have hS : Nonempty S := coneSector_nonempty l u hlt
  have hx : (x : ConeRaw a) ∈ (S.openPartialHomeomorphSubtypeCoe hS).target := by
    simpa [S] using x.property
  have hid : (S.openPartialHomeomorphSubtypeCoe hS).symm x = x := by
    apply Subtype.ext
    have h := (S.openPartialHomeomorphSubtypeCoe hS).right_inv hx
    change (((S.openPartialHomeomorphSubtypeCoe hS).symm x : S) : ConeRaw a) =
      (x : ConeRaw a) at h
    exact h
  change ((coneSectorIsometryEquiv l u hlt hw)
    ((S.openPartialHomeomorphSubtypeCoe hS).symm x) : ℂ) = _
  rw [hid]

theorem coneSectorLocalModel_apply_mk {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    (r : ℝ≥0) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ioo l u) :
    coneSectorLocalModel l u hlt hw (coneRawMk a r (θ : AddCircle a)) =
      coneSectorPolar r θ := by
  let x : coneSector a l u := ⟨coneRawMk a r (θ : AddCircle a), ⟨r, hr, θ, hθ, rfl⟩⟩
  rw [show coneRawMk a r (θ : AddCircle a) = (x : ConeRaw a) from rfl,
    coneSectorLocalModel_apply_subtype]
  exact coneSectorMap_apply_mk hw r hr hθ x.property

theorem coneSectorLocalModel_isometry {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi) :
    Isometry (fun x : coneSector a l u => coneSectorLocalModel l u hlt hw x) := by
  have heq : (fun x : coneSector a l u => coneSectorLocalModel l u hlt hw x) =
      (fun x => (coneSectorIsometryEquiv l u hlt hw x : ℂ)) := by
    funext x
    exact coneSectorLocalModel_apply_subtype l u hlt hw x
  rw [heq]
  exact isometry_subtype_coe.comp (coneSectorIsometryEquiv l u hlt hw).isometry

/-- Every nonvertex point lies in one of these genuinely open local models. -/
theorem coneSector_cover_nonvertex {a : ℝ} [Fact (0 < a)] (x : ConeRaw a)
    (hx : x ≠ coneRawVertex a) :
    ∃ (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi),
      x ∈ (coneSectorLocalModel l u hlt hw).source := by
  obtain ⟨⟨r, α⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective α
  have hr0 : r ≠ 0 := by
    intro hr
    apply hx
    apply (coneRawRadius_eq_zero_iff _).mp
    change r = 0
    exact hr
  have hr : 0 < r := lt_of_le_of_ne bot_le (Ne.symm hr0)
  let ε : ℝ := min (a/8) (Real.pi/4)
  have ha : 0 < a := Fact.out
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεa : ε ≤ a/8 := min_le_left _ _
  have hεπ : ε ≤ Real.pi/4 := min_le_right _ _
  have hlt : θ-ε < θ+ε := by linarith
  have hw : (θ+ε)-(θ-ε) < min (a/2) Real.pi := by
    apply lt_min <;> linarith [Real.pi_pos]
  refine ⟨θ-ε, θ+ε, hlt, hw, ?_⟩
  rw [coneSectorLocalModel_source]
  exact ⟨r, hr, θ, ⟨by linarith, by linarith⟩, rfl⟩

#print axioms coneSectorPolar_eq_polarCoord
#print axioms coneSectorPolar_rotate
#print axioms conePlaneSector_isOpen_principal
#print axioms coneSectorMap
#print axioms coneSectorMap_witness
#print axioms coneSectorMap_surjective
#print axioms coneSector_nonempty
#print axioms conePlaneSector_nonempty
#print axioms coneSectorLocalModel
#print axioms coneSectorLocalModel_apply_subtype
#print axioms coneSector_cover_nonvertex
#print axioms coneSectorLocalModel_source
#print axioms coneSectorLocalModel_target
#print axioms coneSectorLocalModel_apply_mk
#print axioms coneSectorLocalModel_isometry
#print axioms conePlaneSector_isOpen
#print axioms coneSectorMap_isometry
#print axioms coneSectorMap_apply_mk
#print axioms coneSectorIsometryEquiv
#print axioms coneRaw_isOpen_of_preimage
#print axioms coneSector_isOpen
#print axioms coneSectorPolar
#print axioms coneSectorPolar_eq_exp
#print axioms coneSector
#print axioms conePlaneSector
#print axioms coneSector_angle_dist_eq
#print axioms coneSectorPolar_norm_sub
#print axioms coneSector_polar_dist_eq
end Q32Legacy
