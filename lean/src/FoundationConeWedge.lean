import FoundationConeGeodesics
import FoundationConeAtlas

noncomputable section
open Set
open scoped NNReal
namespace Q32Legacy

/-- C075: the closed half-angle domain inside the original cone of angle 2β. -/
def coneWedgeSet (β : ℝ) : Set (ConeRaw (2 * β)) :=
  {q | ∃ r : ℝ≥0, ∃ θ : ℝ, θ ∈ Set.Icc 0 β ∧
    q = coneRawMk (2 * β) r (θ : AddCircle (2 * β))}
abbrev ConeWedge (β : ℝ) := ↥(coneWedgeSet β)

def coneWedgeOpenSet (β : ℝ) : Set (ConeRaw (2 * β)) :=
  {q | ∃ r : ℝ≥0, 0 < r ∧ ∃ θ : ℝ, θ ∈ Set.Ioo 0 β ∧
    q = coneRawMk (2 * β) r (θ : AddCircle (2 * β))}
abbrev ConeWedgeOpen (β : ℝ) := ↥(coneWedgeOpenSet β)

def positiveRealSlit : Set Plane := {z | ¬ (z.im = 0 ∧ 0 ≤ z.re)}

/-- The bounded radial truncation is a compact parameter image. -/
private theorem coneWedgeSet_truncation_compact (β : ℝ) (hβ : 0 < β) (R : ℝ≥0) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    IsCompact {q : ConeRaw (2 * β) | q ∈ coneWedgeSet β ∧ coneRawRadius q ≤ R} := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  classical
  let f : ℝ≥0 × ℝ → ConeRaw (2 * β) :=
    fun p => coneRawMk (2 * β) p.1 (p.2 : AddCircle (2 * β))
  have hf : Continuous f :=
    coneRawMk_continuous.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' (2 * β)).comp continuous_snd))
  have heq : {q : ConeRaw (2 * β) | q ∈ coneWedgeSet β ∧ coneRawRadius q ≤ R} =
      f '' (Set.Icc (0 : ℝ≥0) R ×ˢ Set.Icc (0 : ℝ) β) := by
    ext q
    constructor
    · rintro ⟨⟨r, θ, hθ, rfl⟩, hr⟩
      exact ⟨(r, θ), ⟨⟨bot_le, by simpa using hr⟩, hθ⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      exact ⟨⟨r, θ, hθ, rfl⟩, by simpa [f] using hr.2⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image hf

/-- Closedness is proved by compact radial truncations, not a noncompact image claim. -/
theorem coneWedgeSet_isClosed (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    IsClosed (coneWedgeSet β) := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let R : ℝ≥0 := coneRawRadius x + 1
  let K : Set (ConeRaw (2 * β)) :=
    {q | q ∈ coneWedgeSet β ∧ coneRawRadius q ≤ R}
  have hK : IsClosed K := (coneWedgeSet_truncation_compact β hβ R).isClosed
  let V : Set (ConeRaw (2 * β)) := {q | coneRawRadius q < R} ∩ Kᶜ
  refine ⟨V, ?_, ?_, ?_⟩
  · intro y hy hyW
    apply hy.2
    exact ⟨hyW, le_of_lt hy.1⟩
  · exact (isOpen_lt coneRawRadius_continuous continuous_const).inter hK.isOpen_compl
  · refine ⟨?_, ?_⟩
    · dsimp [R]
      exact lt_add_of_pos_right _ zero_lt_one
    · intro hxK
      exact hx hxK.1

/-- A named certificate for the inherited metric; no new metric is installed. -/
theorem coneWedge_proper (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    ProperSpace (ConeWedge β) := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  exact ProperSpace.of_isClosed (coneWedgeSet_isClosed β hβ)

/-- The two positive-radius boundary rays remain distinct. -/
theorem coneWedgeMk_eq_iff (β : ℝ) (hβ : 0 < β) (r s : ℝ≥0) (θ φ : ℝ)
    (hθ : θ ∈ Set.Icc 0 β) (hφ : φ ∈ Set.Icc 0 β) :
    (coneRawMk (2 * β) r (θ : AddCircle (2 * β)) =
      coneRawMk (2 * β) s (φ : AddCircle (2 * β)) ↔
      r = s ∧ (r = 0 ∨ θ = φ)) := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  have hθ' : θ ∈ Set.Ico (0 : ℝ) (0 + 2 * β) := ⟨hθ.1, by linarith [hθ.2]⟩
  have hφ' : φ ∈ Set.Ico (0 : ℝ) (0 + 2 * β) := ⟨hφ.1, by linarith [hφ.2]⟩
  rw [coneRawMk_eq_iff, AddCircle.coe_eq_coe_iff_of_mem_Ico hθ' hφ']

/-- The full short closed half-cone, including β=π, is isometric to its plane sector. -/
theorem exists_coneWedgePolarIsometry (β : ℝ) (hβ : 0 < β) (hπ : β ≤ Real.pi) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    ∃ E : ConeWedge β ≃ᵢ ↥(coneClosedPlaneSector 0 β),
      ∀ (q : ConeWedge β) (r : ℝ≥0) (θ : ℝ), θ ∈ Set.Icc 0 β →
        q.val = coneRawMk (2 * β) r (θ : AddCircle (2 * β)) →
        (E q).val = coneSectorPolar r θ := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  have ha : β - 0 ≤ (2 * β) / 2 := by linarith
  have hp : β - 0 ≤ Real.pi := by linarith
  let f : coneClosedPlaneSector 0 β → ConeRaw (2 * β) :=
    coneClosedPlaneSectorToCone 0 β
  have hf : Isometry f := coneClosedPlaneSectorToCone_isometry ha hp
  have hfmem (z : coneClosedPlaneSector 0 β) : f z ∈ coneWedgeSet β := by
    obtain ⟨r, θ, hθ, _, hmap⟩ :=
      coneClosedPlaneSectorToCone_witness (a := 2 * β) z
    exact ⟨r, θ, hθ, hmap⟩
  have hrange : Set.range f = coneWedgeSet β := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact hfmem z
    · rintro ⟨r, θ, hθ, hq⟩
      let z : coneClosedPlaneSector 0 β := ⟨coneSectorPolar r θ, ⟨r, θ, hθ, rfl⟩⟩
      refine ⟨z, ?_⟩
      exact (coneClosedPlaneSectorToCone_polar ha hp r hθ).trans hq.symm
  let F : coneClosedPlaneSector 0 β → ConeWedge β := fun z => ⟨f z, hfmem z⟩
  have hF : Isometry F := by
    intro x y
    exact hf x y
  have hFsurj : Function.Surjective F := by
    intro q
    have hq : q.val ∈ Set.range f := hrange.symm ▸ q.property
    obtain ⟨z, hz⟩ := hq
    exact ⟨z, Subtype.ext hz⟩
  let G : coneClosedPlaneSector 0 β ≃ᵢ ConeWedge β :=
    { toEquiv := Equiv.ofBijective F ⟨hF.injective, hFsurj⟩
      isometry_toFun := hF }
  refine ⟨G.symm, ?_⟩
  intro q r θ hθ hq
  let z : coneClosedPlaneSector 0 β := ⟨coneSectorPolar r θ, ⟨r, θ, hθ, rfl⟩⟩
  have hG : G z = q := by
    apply Subtype.ext
    change f z = q.val
    exact (coneClosedPlaneSectorToCone_polar ha hp r hθ).trans hq.symm
  have hE : G.symm q = z := by
    apply G.injective
    simpa using hG.symm
  exact congrArg Subtype.val hE


theorem coneWedgeOpenSet_isOpen (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    IsOpen (coneWedgeOpenSet β) := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  apply coneRaw_isOpen_of_preimage
  let A : Set (AddCircle (2 * β)) :=
    (fun θ : ℝ => (θ : AddCircle (2 * β))) '' Set.Ioo 0 β
  have hA : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have heq : (fun p : ℝ≥0 × AddCircle (2 * β) => coneRawMk (2 * β) p.1 p.2) ⁻¹'
      coneWedgeOpenSet β = {p | 0 < p.1} ∩ Prod.snd ⁻¹' A := by
    ext ⟨r, α⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨s, hs, θ, hθ, heq⟩
      have h := (coneRawMk_eq_iff r s α (θ : AddCircle (2 * β))).mp heq
      have hr : 0 < r := h.1 ▸ hs
      refine ⟨hr, θ, hθ, ?_⟩
      exact (h.2.resolve_left (ne_of_gt hr)).symm
    · rintro ⟨hr, θ, hθ, hα⟩
      refine ⟨r, hr, θ, hθ, ?_⟩
      exact (coneRawMk_eq_iff r r α (θ : AddCircle (2 * β))).2 ⟨rfl, Or.inr hα.symm⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_fst).inter (hA.preimage continuous_snd)


/-- Canonical open-domain angle, used only inside this module. -/
private def coneWedgeOpenAngle (β : ℝ) (q : ConeWedgeOpen β) : ℝ :=
  Classical.choose (Classical.choose_spec q.property).2

private theorem coneWedgeOpenAngle_spec (β : ℝ) (q : ConeWedgeOpen β) :
    0 < coneRawRadius q.val ∧ coneWedgeOpenAngle β q ∈ Set.Ioo 0 β ∧
      q.val = coneRawMk (2 * β) (coneRawRadius q.val)
        (coneWedgeOpenAngle β q : AddCircle (2 * β)) := by
  let r : ℝ≥0 := Classical.choose q.property
  have hr := Classical.choose_spec q.property
  have hθ := Classical.choose_spec hr.2
  have hrad : coneRawRadius q.val = r := by
    rw [hθ.2, coneRawRadius_mk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrad]
    exact hr.1
  · exact hθ.1
  · rw [hrad]
    exact hθ.2

/-- A genuine narrow-sector lift computes the canonical angle near each open-wedge point. -/
private theorem coneWedgeOpenAngle_local_lift (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    ∀ q : ConeWedgeOpen β,
      ∃ (l u : ℝ) (hlt : l < u) (hw : u - l < min ((2 * β) / 2) Real.pi),
        0 ≤ l ∧ u ≤ β ∧ q.val ∈ coneSector (2 * β) l u ∧
        ∀ z : ConeWedgeOpen β, z.val ∈ coneSector (2 * β) l u →
          coneWedgeOpenAngle β z =
            conePlaneSectorLift l u (coneSectorLocalModel l u hlt hw z.val) := by
  intro q
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  obtain ⟨hr, hθ, hq⟩ := coneWedgeOpenAngle_spec β q
  let θ := coneWedgeOpenAngle β q
  let δ : ℝ := min (min (θ / 2) ((β - θ) / 2)) (min β Real.pi / 4)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (lt_min (by linarith [hθ.1]) (by linarith [hθ.2]))
      (div_pos (lt_min hβ Real.pi_pos) (by norm_num))
  have hδθ : δ ≤ θ / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hδβ : δ ≤ (β - θ) / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hδw : δ ≤ min β Real.pi / 4 := min_le_right _ _
  let l := θ - δ
  let u := θ + δ
  have hlt : l < u := by dsimp [l, u]; linarith
  have hl' : 0 < l := by dsimp [l]; linarith [hθ.1]
  have hu' : u < β := by dsimp [u]; linarith [hθ.2]
  have hl : 0 ≤ l := le_of_lt hl'
  have hu : u ≤ β := le_of_lt hu'
  have hθlu : θ ∈ Set.Ioo l u := by
    dsimp [l, u]; constructor <;> linarith
  have hw : u - l < min ((2 * β) / 2) Real.pi := by
    have hm : 0 < min β Real.pi := lt_min hβ Real.pi_pos
    have hwidth : u - l < min β Real.pi := by dsimp [l, u]; linarith
    have hhalf : (2 * β) / 2 = β := by ring
    rw [hhalf]
    exact hwidth
  refine ⟨l, u, hlt, hw, hl, hu, ?_, ?_⟩
  · exact ⟨coneRawRadius q.val, hr, θ, hθlu, hq⟩
  · intro z hz
    obtain ⟨s, hs, φ, hφ, hz⟩ := hz
    obtain ⟨hzr, hzθ, hzmk⟩ := coneWedgeOpenAngle_spec β z
    have hφ' : φ ∈ Set.Icc 0 β := ⟨le_trans hl (le_of_lt hφ.1),
      le_trans (le_of_lt hφ.2) hu⟩
    have heq := (coneWedgeMk_eq_iff β hβ (coneRawRadius z.val) s
      (coneWedgeOpenAngle β z) φ
      ⟨le_of_lt hzθ.1, le_of_lt hzθ.2⟩ hφ').mp (hzmk.symm.trans hz)
    have hangle : coneWedgeOpenAngle β z = φ := heq.2.resolve_left (ne_of_gt hzr)
    rw [hz, coneSectorLocalModel_apply_mk l u hlt hw s hs hφ,
      conePlaneSectorLift_apply (lt_of_lt_of_le hw (min_le_right _ _)) s hs hφ]
    exact hangle


private theorem coneWedgeOpenAngle_continuous (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    Continuous (coneWedgeOpenAngle β) := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨l, u, hlt, hw, hl, hu, hq, hformula⟩ :=
    coneWedgeOpenAngle_local_lift β hβ q
  let U : Set (ConeWedgeOpen β) := Subtype.val ⁻¹' coneSector (2 * β) l u
  have hU : IsOpen U := (coneSector_isOpen l u hlt hw).preimage continuous_subtype_val
  have hqsource : q.val ∈ (coneSectorLocalModel l u hlt hw).source := by
    simpa using hq
  have hqtarget : coneSectorLocalModel l u hlt hw q.val ∈ conePlaneSector l u := by
    simpa using (coneSectorLocalModel l u hlt hw).map_source hqsource
  have hm : ContinuousAt (fun z : ConeWedgeOpen β =>
      coneSectorLocalModel l u hlt hw z.val) q :=
    ((coneSectorLocalModel l u hlt hw).continuousOn.continuousAt
      ((coneSectorLocalModel l u hlt hw).open_source.mem_nhds hqsource)).comp
        continuous_subtype_val.continuousAt
  have hp : ContinuousAt (conePlaneSectorLift l u)
      (coneSectorLocalModel l u hlt hw q.val) :=
    (conePlaneSectorLift_continuousOn (lt_of_lt_of_le hw (min_le_right _ _))).continuousAt
      ((conePlaneSector_isOpen l u hlt (lt_of_lt_of_le hw (min_le_right _ _))).mem_nhds hqtarget)
  have heq : (fun z : ConeWedgeOpen β => coneWedgeOpenAngle β z) =ᶠ[nhds q]
      (fun z => conePlaneSectorLift l u (coneSectorLocalModel l u hlt hw z.val)) := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact hformula z hz
  have hcomp : ContinuousAt (fun z : ConeWedgeOpen β =>
      conePlaneSectorLift l u (coneSectorLocalModel l u hlt hw z.val)) q := by
    exact ContinuousAt.comp' (f := fun z : ConeWedgeOpen β =>
      coneSectorLocalModel l u hlt hw z.val) hp hm
  exact hcomp.congr_of_eventuallyEq heq

/-- Actual parameter homeomorphism, with the inherited cone topology on its source. -/
private theorem coneWedgeOpen_parameterHomeomorph (β : ℝ) (hβ : 0 < β) :
    letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
    ∃ P : ConeWedgeOpen β ≃ₜ ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 β),
      ∀ (q : ConeWedgeOpen β) (r : ℝ≥0) (θ : ℝ), 0 < r → θ ∈ Set.Ioo 0 β →
        q.val = coneRawMk (2 * β) r (θ : AddCircle (2 * β)) →
        (P q).val = ((r : ℝ), θ) := by
  letI : Fact (0 < 2 * β) := ⟨mul_pos two_pos hβ⟩
  let P : ConeWedgeOpen β → ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 β) := fun q =>
    ⟨((coneRawRadius q.val : ℝ), coneWedgeOpenAngle β q),
      ⟨by exact_mod_cast (coneWedgeOpenAngle_spec β q).1,
        (coneWedgeOpenAngle_spec β q).2.1⟩⟩
  let Q : ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 β) → ConeWedgeOpen β := fun p =>
    ⟨coneRawMk (2 * β) ⟨p.val.1, le_of_lt p.property.1⟩
        (p.val.2 : AddCircle (2 * β)),
      ⟨⟨p.val.1, le_of_lt p.property.1⟩, by exact_mod_cast p.property.1,
        p.val.2, p.property.2, rfl⟩⟩
  have hQP : Function.LeftInverse Q P := by
    intro q
    apply Subtype.ext
    change coneRawMk (2 * β) (coneRawRadius q.val)
      (coneWedgeOpenAngle β q : AddCircle (2 * β)) = q.val
    exact (coneWedgeOpenAngle_spec β q).2.2.symm
  have hPQ : Function.RightInverse Q P := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hr : (0 : ℝ≥0) < ⟨p.val.1, le_of_lt p.property.1⟩ := by
        exact_mod_cast p.property.1
      have heq := (coneWedgeMk_eq_iff β hβ
        ⟨p.val.1, le_of_lt p.property.1⟩ (coneRawRadius (Q p).val)
        p.val.2 (coneWedgeOpenAngle β (Q p))
        ⟨le_of_lt p.property.2.1, le_of_lt p.property.2.2⟩
        ⟨le_of_lt (coneWedgeOpenAngle_spec β (Q p)).2.1.1,
          le_of_lt (coneWedgeOpenAngle_spec β (Q p)).2.1.2⟩).mp
            (coneWedgeOpenAngle_spec β (Q p)).2.2
      exact (heq.2.resolve_left (ne_of_gt hr)).symm
  have hPcont : Continuous P := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp
      (coneRawRadius_continuous.comp continuous_subtype_val)).prodMk
        (coneWedgeOpenAngle_continuous β hβ)
  have hQcont : Continuous Q := by
    have hf : Continuous (fun p : ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 β) =>
        ((⟨p.val.1, le_of_lt p.property.1⟩ : ℝ≥0),
          (p.val.2 : AddCircle (2 * β)))) := by
      apply Continuous.prodMk
      · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
      · exact (AddCircle.continuous_mk' (2 * β)).comp
          (continuous_snd.comp continuous_subtype_val)
    exact (coneRawMk_continuous.comp hf).subtype_mk _
  let E : ConeWedgeOpen β ≃ₜ ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 β) :=
    { toFun := P
      invFun := Q
      left_inv := hQP
      right_inv := hPQ
      continuous_toFun := hPcont
      continuous_invFun := hQcont }
  refine ⟨E, ?_⟩
  intro q r θ hr hθ hq
  have hs := coneWedgeOpenAngle_spec β q
  have heq := (coneWedgeMk_eq_iff β hβ (coneRawRadius q.val) r
      (coneWedgeOpenAngle β q) θ
      ⟨le_of_lt hs.2.1.1, le_of_lt hs.2.1.2⟩
      ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩).mp (hs.2.2.symm.trans hq)
  change ((coneRawRadius q.val : ℝ), coneWedgeOpenAngle β q) = ((r : ℝ), θ)
  exact Prod.ext (congrArg (fun x : ℝ≥0 => (x : ℝ)) heq.1)
    (heq.2.resolve_left (ne_of_gt hs.1))

/-- Rotated principal polar chart for the plane cut along the positive real ray. -/
private theorem coneWedgeSlit_planeParameterHomeomorph :
    ∃ P : ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 (2 * Real.pi)) ≃ₜ ↥positiveRealSlit,
      ∀ (u : ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 (2 * Real.pi)))
        (r : ℝ≥0) (θ : ℝ), u.val = ((r : ℝ), θ) →
        (P u).val = coneSectorPolar r θ := by
  let A : ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 (2 * Real.pi)) ≃ₜ
      Complex.polarCoord.target :=
    { toFun := fun u => ⟨(u.val.1, u.val.2 - Real.pi), by
        rw [Complex.polarCoord_target]
        exact ⟨u.property.1, by
          constructor <;> linarith [u.property.2.1, u.property.2.2]⟩⟩
      invFun := fun v => ⟨(v.val.1, v.val.2 + Real.pi), by
        have hv := v.property
        change 0 < v.val.1 ∧ -Real.pi < v.val.2 ∧ v.val.2 < Real.pi at hv
        exact ⟨hv.1, by
          constructor <;> linarith [hv.2.1, hv.2.2]⟩⟩
      left_inv := by intro u; apply Subtype.ext; simp
      right_inv := by intro v; apply Subtype.ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let B : Complex.polarCoord.source ≃ₜ ↥positiveRealSlit :=
    { toFun := fun z => ⟨-z.val, by
        have hz := z.property
        change 0 < z.val.re ∨ z.val.im ≠ 0 at hz
        change ¬ ((-z.val).im = 0 ∧ 0 ≤ (-z.val).re)
        simp only [Complex.neg_im, Complex.neg_re]
        rintro ⟨him, hre⟩
        rcases hz with hz | hz
        · linarith
        · apply hz; linarith⟩
      invFun := fun z => ⟨-z.val, by
        rw [Complex.polarCoord_source, Complex.mem_slitPlane_iff]
        simp only [Complex.neg_re, Complex.neg_im]
        by_cases him : z.val.im = 0
        · left
          have hr : ¬ 0 ≤ z.val.re := by
            intro hr
            exact z.property ⟨him, hr⟩
          linarith
        · right; exact neg_ne_zero.mpr him⟩
      left_inv := by intro z; apply Subtype.ext; simp
      right_inv := by intro z; apply Subtype.ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(A.trans Complex.polarCoord.toHomeomorphSourceTarget.symm).trans B, ?_⟩
  intro u r θ hu
  change -Complex.polarCoord.symm (u.val.1, u.val.2 - Real.pi) = coneSectorPolar r θ
  rw [hu]
  apply Complex.ext <;>
    simp [Complex.polarCoord_symm_apply, coneSectorPolar, Real.cos_sub_pi, Real.sin_sub_pi] <;>
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, true_or]


/-- A polar-form homeomorphism preserves the original distances on genuine local neighborhoods. -/
private theorem coneWedgeSlit_polar_local_isometry :
    letI : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩
    ∀ H : ConeWedgeOpen (2 * Real.pi) ≃ₜ ↥positiveRealSlit,
      (∀ (q : ConeWedgeOpen (2 * Real.pi)) (r : ℝ≥0) (θ : ℝ),
        0 < r → θ ∈ Set.Ioo 0 (2 * Real.pi) →
        q.val = coneRawMk (2 * (2 * Real.pi)) r (θ : AddCircle (2 * (2 * Real.pi))) →
        (H q).val = coneSectorPolar r θ) →
      ∀ q : ConeWedgeOpen (2 * Real.pi),
        ∃ U : Set (ConeWedgeOpen (2 * Real.pi)), IsOpen U ∧ q ∈ U ∧
          Isometry (fun z : U => H z.val) := by
  letI : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩
  intro H hH q
  obtain ⟨r, hr, θ, hθ, hq⟩ := q.property
  let ε : ℝ := min (θ / 2) (min ((2 * Real.pi - θ) / 2) (Real.pi / 4))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (half_pos hθ.1)
      (lt_min (half_pos (sub_pos.mpr hθ.2)) (by positivity))
  have hεθ : ε ≤ θ / 2 := min_le_left _ _
  have hεu : ε ≤ (2 * Real.pi - θ) / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hεπ : ε ≤ Real.pi / 4 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let l : ℝ := θ - ε
  let u : ℝ := θ + ε
  have hl : 0 < l := by dsimp [l]; linarith [hθ.1]
  have hu : u < 2 * Real.pi := by dsimp [u]; linarith [hθ.2]
  have hlt : l < u := by dsimp [l, u]; linarith
  have hθlu : θ ∈ Set.Ioo l u := by
    dsimp [l, u]
    constructor <;> linarith
  have hw : u - l < min ((2 * (2 * Real.pi)) / 2) Real.pi := by
    apply lt_min
    · dsimp [l, u]; linarith [Real.pi_pos]
    · dsimp [l, u]; linarith [Real.pi_pos]
  let U : Set (ConeWedgeOpen (2 * Real.pi)) :=
    Subtype.val ⁻¹' coneSector (2 * (2 * Real.pi)) l u
  refine ⟨U, (coneSector_isOpen l u hlt hw).preimage continuous_subtype_val, ?_, ?_⟩
  · change q.val ∈ coneSector (2 * (2 * Real.pi)) l u
    exact ⟨r, hr, θ, hθlu, hq⟩
  · have hcompat (z : U) :
        (H z.val).val = coneSectorLocalModel l u hlt hw z.val.val := by
      obtain ⟨s, hs, φ, hφ, hz⟩ := z.property
      have hφ' : φ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨lt_trans hl hφ.1, lt_trans hφ.2 hu⟩
      rw [hH z.val s φ hs hφ' hz, hz,
        coneSectorLocalModel_apply_mk l u hlt hw s hs hφ]
    apply Isometry.of_dist_eq
    intro x y
    change dist (H x.val).val (H y.val).val = dist x.val.val y.val.val
    rw [hcompat x, hcompat y]
    exact (coneSectorLocalModel_isometry l u hlt hw).dist_eq
      (⟨x.val.val, x.property⟩ : coneSector (2 * (2 * Real.pi)) l u)
      ⟨y.val.val, y.property⟩


/-- C075: a slit homeomorphism and local, not global, polar isometries. -/
theorem exists_coneWedgeSlitHomeomorph :
    letI : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩
    ∃ H : ConeWedgeOpen (2 * Real.pi) ≃ₜ ↥positiveRealSlit,
      (∀ (q : ConeWedgeOpen (2 * Real.pi)) (r : ℝ≥0) (θ : ℝ),
        0 < r → θ ∈ Set.Ioo 0 (2 * Real.pi) →
        q.val = coneRawMk (2 * (2 * Real.pi)) r (θ : AddCircle (2 * (2 * Real.pi))) →
        (H q).val = coneSectorPolar r θ) ∧
      (∀ q : ConeWedgeOpen (2 * Real.pi),
        ∃ U : Set (ConeWedgeOpen (2 * Real.pi)), IsOpen U ∧ q ∈ U ∧
          Isometry (fun z : U => H z.val)) := by
  letI : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩
  obtain ⟨P, hP⟩ := coneWedgeOpen_parameterHomeomorph (2 * Real.pi) Real.two_pi_pos
  obtain ⟨S, hS⟩ := coneWedgeSlit_planeParameterHomeomorph
  let H : ConeWedgeOpen (2 * Real.pi) ≃ₜ ↥positiveRealSlit := P.trans S
  have hH : ∀ (q : ConeWedgeOpen (2 * Real.pi)) (r : ℝ≥0) (θ : ℝ),
      0 < r → θ ∈ Set.Ioo 0 (2 * Real.pi) →
      q.val = coneRawMk (2 * (2 * Real.pi)) r (θ : AddCircle (2 * (2 * Real.pi))) →
      (H q).val = coneSectorPolar r θ := by
    intro q r θ hr hθ hq
    exact hS (P q) r θ (hP q r θ hr hθ hq)
  exact ⟨H, hH, coneWedgeSlit_polar_local_isometry H hH⟩

#print axioms coneWedgeSet_truncation_compact
#print axioms coneWedgeOpenAngle_spec
#print axioms coneWedgeOpenAngle_local_lift
#print axioms coneWedgeOpenAngle_continuous
#print axioms coneWedgeOpen_parameterHomeomorph
#print axioms coneWedgeSlit_planeParameterHomeomorph
#print axioms coneWedgeSlit_polar_local_isometry
#print axioms coneWedgeSet_isClosed
#print axioms coneWedge_proper
#print axioms coneWedgeMk_eq_iff
#print axioms exists_coneWedgePolarIsometry
#print axioms coneWedgeOpenSet_isOpen
#print axioms exists_coneWedgeSlitHomeomorph
end Q32Legacy
