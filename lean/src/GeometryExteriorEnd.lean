import GeometryFiniteVacancy
import GeometryCompletionInterior
import GeometryFoldProper

/-! The actual position coordinate on the exterior of an unbounded mirror component. -/

open Set

namespace Q32Legacy

/-- The Euclidean exterior of the closed ball of radius `R` about the origin. -/
def mirrorExterior (R : ℝ) : Set Plane := {p | R < ‖p‖}

/-- The canonical position coordinate on any subset of the original domain. -/
private noncomputable def positionHomeomorph (U A : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (hAU : A ⊆ U) :
    {z : IntrinsicCompletion U // intrinsicCompletionPosition U z ∈ A} ≃ₜ A where
  toFun z := ⟨intrinsicCompletionPosition U z.1, z.2⟩
  invFun p := ⟨intrinsicCompletionInclusion U
    ((intrinsicDomainHomeomorph U).symm ⟨p.1, hAU p.2⟩), by
      simpa only [intrinsicDomainHomeomorph_symm_apply, intrinsicCompletionPosition_inclusion,
        intrinsicDomainPosition] using p.2⟩
  left_inv z := by
    apply Subtype.ext
    change intrinsicCompletionInclusion U
      (IntrinsicDomain.mk ⟨intrinsicCompletionPosition U z.1, hAU z.2⟩) = z.1
    exact (intrinsicCompletion_eq_inclusion_of_position_mem U z.1 (hAU z.2)).symm
  right_inv p := by
    apply Subtype.ext
    simp only [intrinsicDomainHomeomorph_symm_apply, intrinsicCompletionPosition_inclusion,
      intrinsicDomainPosition]
  continuous_toFun := ((intrinsicCompletionPosition_continuous U).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((intrinsicCompletionInclusion_isometry U).continuous.comp
    ((intrinsicDomainHomeomorph U).symm.continuous_toFun.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- The canonical coordinate is an isometry on a sufficiently small actual ball. -/
private theorem positionHomeomorph_locally_isometry (U A : Set ℂ)
    [Fact (IsOpen U)] [Fact (IsConnected U)] (hAU : A ⊆ U)
    (x : {z : IntrinsicCompletion U // intrinsicCompletionPosition U z ∈ A}) :
    ∃ V : Set {z : IntrinsicCompletion U // intrinsicCompletionPosition U z ∈ A},
      IsOpen V ∧ x ∈ V ∧ Isometry (fun y : V => (positionHomeomorph U A hAU y.1 : ℂ)) := by
  let p : U := ⟨intrinsicCompletionPosition U x.1, hAU x.2⟩
  obtain ⟨r, hr, hball, heq⟩ := intrinsicEDist_locally_eq_edist (Fact.out : IsOpen U) p
  let V : Set {z : IntrinsicCompletion U // intrinsicCompletionPosition U z ∈ A} :=
    {y | intrinsicCompletionPosition U y.1 ∈ Metric.ball (p : ℂ) r}
  refine ⟨V, ?_, ?_, ?_⟩
  · exact Metric.isOpen_ball.preimage ((intrinsicCompletionPosition_continuous U).comp
      continuous_subtype_val)
  · exact Metric.mem_ball_self hr
  · intro y z
    let py : U := ⟨intrinsicCompletionPosition U y.1.1, hAU y.1.2⟩
    let pz : U := ⟨intrinsicCompletionPosition U z.1.1, hAU z.1.2⟩
    have hy : y.1.1 = intrinsicCompletionInclusion U (IntrinsicDomain.mk py) :=
      intrinsicCompletion_eq_inclusion_of_position_mem U y.1.1 (hAU y.1.2)
    have hz : z.1.1 = intrinsicCompletionInclusion U (IntrinsicDomain.mk pz) :=
      intrinsicCompletion_eq_inclusion_of_position_mem U z.1.1 (hAU z.1.2)
    change edist (intrinsicCompletionPosition U y.1.1)
      (intrinsicCompletionPosition U z.1.1) = edist y z
    calc
      edist (intrinsicCompletionPosition U y.1.1)
          (intrinsicCompletionPosition U z.1.1) = intrinsicEDist U py pz :=
        (heq py pz y.2 z.2).symm
      _ = edist (IntrinsicDomain.mk py) (IntrinsicDomain.mk pz) :=
        (intrinsicDomain_edist_eq U _ _).symm
      _ = edist (intrinsicCompletionInclusion U (IntrinsicDomain.mk py))
          (intrinsicCompletionInclusion U (IntrinsicDomain.mk pz)) :=
        ((intrinsicCompletionInclusion_isometry U).edist_eq _ _).symm
      _ = edist y z := by rw [Subtype.edist_eq, Subtype.edist_eq, hy, hz]

/-- The planar exterior is preconnected, as the radial image of a ray times a circle.
This is the concrete polar-coordinate argument from `GeometryExterior`, whose
corresponding helper is private to that module. -/
private theorem mirrorExterior_preconnected (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (mirrorExterior R) := by
  let S : Set (ℝ × ℂ) := Set.Ioi R ×ˢ Metric.sphere (0 : ℂ) 1
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hs : IsPreconnected S :=
    isPreconnected_Ioi.prod (isPreconnected_sphere
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ) 1)
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have himage : f '' S = mirrorExterior R := by
    ext z
    constructor
    · rintro ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hr' : 0 ≤ r := le_trans hR (le_of_lt hr)
      simp only [mirrorExterior, Set.mem_setOf_eq, f, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr', hw', mul_one]
      exact hr
    · intro hz
      have hz' : 0 < ‖z‖ := lt_of_le_of_lt hR hz
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ?_, ?_⟩
      · constructor
        · exact hz
        · simp [inv_mul_cancel₀ hz'.ne']
      · change (‖z‖ : ℝ) • (‖z‖⁻¹ • z) = z
        rw [← mul_smul, mul_inv_cancel₀ hz'.ne', one_smul]
  rw [← himage]
  exact hs.image f hf.continuousOn

#print axioms mirrorExterior
#print axioms positionHomeomorph
#print axioms positionHomeomorph_locally_isometry
#print axioms mirrorExterior_preconnected

end Q32Legacy

namespace Q32Legacy.MirrorEnvironment

/-- The specified unbounded component has a canonical locally Euclidean exterior
and the inverse image of its complementary closed ball is compact. -/
theorem exists_exterior_completion_end (E : Q32Legacy.MirrorEnvironment) [Finite E.Index]
    (hE : Q32Legacy.GeneralPosition E) (q : Q32Legacy.Plane)
    [Fact (IsOpen (Q32Legacy.vacantComponent E q))]
    [Fact (IsConnected (Q32Legacy.vacantComponent E q))]
    (hU : ¬ Bornology.IsBounded (Q32Legacy.vacantComponent E q)) :
    ∃ R : ℝ, 0 < R ∧ E.mirrors ⊆ Metric.closedBall (0 : Q32Legacy.Plane) R ∧
      Q32Legacy.mirrorExterior R ⊆ Q32Legacy.vacantComponent E q ∧
      IsCompact (Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ⁻¹'
        Metric.closedBall (0 : Q32Legacy.Plane) R) ∧
      (let Ω := Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) ⁻¹'
          Q32Legacy.mirrorExterior R
       ∃ e : Ω ≃ₜ Q32Legacy.mirrorExterior R,
         (∀ x : Ω, (e x : Q32Legacy.Plane) =
           Q32Legacy.intrinsicCompletionPosition (Q32Legacy.vacantComponent E q) x.1) ∧
         ∀ x : Ω, ∃ V : Set Ω, IsOpen V ∧ x ∈ V ∧
           Isometry (fun y : V => (e y : Q32Legacy.Plane))) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp E.isCompact_mirrors_of_finite.isBounded
  let R : ℝ := max C 0 + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right C 0]
  have hCR : C ≤ R := by
    dsimp [R]
    linarith [le_max_left C 0]
  have hmir : E.mirrors ⊆ Metric.closedBall (0 : Q32Legacy.Plane) R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC z hz).trans hCR
  have hAvac : Q32Legacy.mirrorExterior R ⊆ E.vacant := by
    intro z hz hzF
    exact (not_le_of_gt hz) ((hC z hzF).trans hCR)
  have hmeet : ∃ z, z ∈ Q32Legacy.vacantComponent E q ∧ z ∈ Q32Legacy.mirrorExterior R := by
    by_contra hn
    apply hU
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨R, ?_⟩
    intro z hz
    apply le_of_not_gt
    intro h
    exact hn ⟨z, hz, h⟩
  have hA : Q32Legacy.mirrorExterior R ⊆ Q32Legacy.vacantComponent E q := by
    obtain ⟨z, hz, hzA⟩ := hmeet
    have h := (Q32Legacy.mirrorExterior_preconnected R hR.le).subset_connectedComponentIn hzA hAvac
    change z ∈ connectedComponentIn E.vacant q at hz
    rw [← connectedComponentIn_eq hz] at h
    exact h
  refine ⟨R, hR, hmir, hA, E.isCompact_position_preimage hE q _
    (isCompact_closedBall _ _), ?_⟩
  let U := Q32Legacy.vacantComponent E q
  let A := Q32Legacy.mirrorExterior R
  let e := Q32Legacy.positionHomeomorph U A hA
  refine ⟨e, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    exact Q32Legacy.positionHomeomorph_locally_isometry U A hA x

#print axioms exists_exterior_completion_end

end Q32Legacy.MirrorEnvironment
