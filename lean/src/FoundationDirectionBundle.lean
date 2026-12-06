import FoundationFlatCocycle

/-! The set-theoretic direction bundle of the unique oriented flat atlas.
No topology or measure is installed on the quotient. -/

noncomputable section
open Set
namespace Q32Legacy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- The self transition is the identity, by local uniqueness of rigid motions. -/
theorem flatChartMotion_self (h : OrientedFlatAtlas M)
    {e : OpenPartialHomeomorph M Plane} (he : e ∈ atlas Plane M)
    (p : M) (hp : p ∈ e.source) :
    flatChartMotion h he he p hp hp = OrientedRigidMotion.one := by
  unfold flatChartMotion
  apply flatLocalMotion_eq_of_local _ _ _ e.open_target (e.map_source hp)
  intro z hz
  change e (e.symm z) = OrientedRigidMotion.one.apply z
  rw [e.right_inv hz, OrientedRigidMotion.one_apply]

/-- An actual member of the manifold's unique atlas. -/
def DirectionChart (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] :=
  {e : OpenPartialHomeomorph M Plane // e ∈ atlas Plane M}

/-- A genuine local chart, point in its source, and oriented angle. -/
structure DirectionRepresentative (M : Type*) [TopologicalSpace M]
    [ChartedSpace Plane M] where
  chart : DirectionChart M
  point : M
  mem_source : point ∈ chart.val.source
  angle : Real.Angle

/-- At a common base point, angles differ by the actual local chart motion. -/
def directionRel (h : OrientedFlatAtlas M)
    (u v : DirectionRepresentative M) : Prop :=
  ∃ hp : u.point = v.point,
    v.angle = u.angle +
      (flatChartMotion h u.chart.property v.chart.property
        u.point u.mem_source (hp.symm ▸ v.mem_source)).angle

theorem directionRel_refl (h : OrientedFlatAtlas M) (u : DirectionRepresentative M) :
    directionRel h u u := by
  refine ⟨rfl, ?_⟩
  simp [flatChartMotion_self, OrientedRigidMotion.one]

theorem directionRel_symm (h : OrientedFlatAtlas M) {u v : DirectionRepresentative M}
    (huv : directionRel h u v) : directionRel h v u := by
  rcases u with ⟨i, p, hi, a⟩
  rcases v with ⟨j, q, hj, b⟩
  rcases huv with ⟨hp, ha⟩
  cases hp
  refine ⟨rfl, ?_⟩
  dsimp at ha ⊢
  rw [flatChartAngle_inverse h i.property j.property p hi hj]
  rw [ha]
  abel

theorem directionRel_trans (h : OrientedFlatAtlas M) {u v w : DirectionRepresentative M}
    (huv : directionRel h u v) (hvw : directionRel h v w) : directionRel h u w := by
  rcases u with ⟨i, p, hi, a⟩
  rcases v with ⟨j, q, hj, b⟩
  rcases w with ⟨k, r, hk, c⟩
  rcases huv with ⟨hp, ha⟩
  rcases hvw with ⟨hq, hb⟩
  cases hp
  cases hq
  refine ⟨rfl, ?_⟩
  dsimp at ha hb ⊢
  rw [flatChartAngle_cocycle h i.property j.property k.property p hi hj hk]
  rw [hb, ha]
  abel

/-- The equivalence relation is proved from self, inverse, and cocycle. -/
def directionSetoid (h : OrientedFlatAtlas M) : Setoid (DirectionRepresentative M) where
  r := directionRel h
  iseqv := ⟨directionRel_refl h, fun huv => directionRel_symm h huv,
    fun huv hvw => directionRel_trans h huv hvw⟩

/-- The actual quotient of local directions, not a globally trivial product. -/
def DirectionBundle (h : OrientedFlatAtlas M) := Quotient (directionSetoid h)

/-- Descend the common base point to the quotient. -/
def directionProj (h : OrientedFlatAtlas M) : DirectionBundle h → M :=
  Quotient.lift (fun u => u.point) (fun _ _ huv => huv.choose)

/-- The quotient class of a local direction. -/
def directionMk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) : DirectionBundle h :=
  Quotient.mk (directionSetoid h) ⟨e, p, hp, θ⟩

@[simp] theorem directionProj_mk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) :
    directionProj h (directionMk h e p hp θ) = p := rfl

/-- Equality of arbitrary quotient constructors is exactly the actual transition relation. -/
theorem directionRepresentative_mk_eq_iff (h : OrientedFlatAtlas M)
    (u v : DirectionRepresentative M) :
    (Quotient.mk (directionSetoid h) u : DirectionBundle h) =
      Quotient.mk (directionSetoid h) v ↔ directionRel h u v := by
  constructor
  · exact Quotient.exact
  · intro huv
    apply Quotient.sound
    exact huv

theorem directionMk_eq_iff (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (p q : M)
    (hpi : p ∈ ei.val.source) (hqj : q ∈ ej.val.source) (a b : Real.Angle) :
    directionMk h ei p hpi a = directionMk h ej q hqj b ↔
      directionRel h ⟨ei, p, hpi, a⟩ ⟨ej, q, hqj, b⟩ :=
  directionRepresentative_mk_eq_iff h _ _

/-- The explicit inverse of the local chart: create a class in the given chart. -/
def directionLocalMk (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (x : e.val.source × Real.Angle) :
    {q : DirectionBundle h // directionProj h q ∈ e.val.source} :=
  ⟨directionMk h e x.1 x.1.property x.2, by simpa using x.1.property⟩

theorem directionLocalMk_injective (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Function.Injective (directionLocalMk h e) := by
  rintro ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, b⟩ heq
  have hr : directionRel h ⟨e, p, hp, a⟩ ⟨e, q, hq, b⟩ :=
    Quotient.exact (congrArg Subtype.val heq)
  rcases hr with ⟨hpq, ha⟩
  cases hpq
  dsimp at ha
  simp [flatChartMotion_self, OrientedRigidMotion.one] at ha
  cases ha
  rfl

theorem directionLocalMk_surjective (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    Function.Surjective (directionLocalMk h e) := by
  rintro ⟨q, hq⟩
  refine Quotient.inductionOn q ?_ hq
  intro u hp
  have hp' : u.point ∈ e.val.source := hp
  refine ⟨(⟨u.point, hp'⟩, u.angle +
    (flatChartMotion h u.chart.property e.property u.point u.mem_source hp').angle), ?_⟩
  apply Subtype.ext
  apply Eq.symm
  apply Quotient.sound
  exact ⟨rfl, rfl⟩

/-- Genuine set-theoretic local equivalence; its inverse is `directionLocalMk`. -/
def directionLocalEquiv (h : OrientedFlatAtlas M) (e : DirectionChart M) :
    {q : DirectionBundle h // directionProj h q ∈ e.val.source} ≃
      (e.val.source × Real.Angle) :=
  (Equiv.ofBijective (directionLocalMk h e)
    ⟨directionLocalMk_injective h e, directionLocalMk_surjective h e⟩).symm

@[simp] theorem directionLocalEquiv_symm_apply (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (x : e.val.source × Real.Angle) :
    (directionLocalEquiv h e).symm x = directionLocalMk h e x := rfl

theorem directionLocalEquiv_base (h : OrientedFlatAtlas M) (e : DirectionChart M)
    (q : {q : DirectionBundle h // directionProj h q ∈ e.val.source}) :
    ((directionLocalEquiv h e q).1 : M) = directionProj h q.1 := by
  have heq := (directionLocalEquiv h e).symm_apply_apply q
  have hb := congrArg (fun z : {q : DirectionBundle h // directionProj h q ∈ e.val.source} =>
    directionProj h z.1) heq
  change ((directionLocalEquiv h e q).1 : M) = directionProj h q.1 at hb
  exact hb

@[simp] theorem directionLocalEquiv_mk (h : OrientedFlatAtlas M)
    (e : DirectionChart M) (p : M) (hp : p ∈ e.val.source) (θ : Real.Angle) :
    directionLocalEquiv h e ⟨directionMk h e p hp θ, by simpa using hp⟩ =
      (⟨p, hp⟩, θ) := by
  exact (directionLocalEquiv h e).apply_symm_apply (⟨p, hp⟩, θ)

/-- Coordinates of any local representative in any chart containing its point. -/
theorem directionLocalEquiv_mk_change (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (p : M) (hpi : p ∈ ei.val.source)
    (hpj : p ∈ ej.val.source) (θ : Real.Angle) :
    (directionLocalEquiv h ej ⟨directionMk h ei p hpi θ, by simpa using hpj⟩).2 =
      θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle := by
  have heq : directionMk h ei p hpi θ =
      directionMk h ej p hpj (θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle) := by
    apply Quotient.sound
    exact ⟨rfl, rfl⟩
  have hs : (⟨directionMk h ei p hpi θ, by simpa using hpj⟩ :
      {q : DirectionBundle h // directionProj h q ∈ ej.val.source}) =
      ⟨directionMk h ej p hpj (θ + (flatChartMotion h ei.property ej.property p hpi hpj).angle),
        by simpa using hpj⟩ := Subtype.ext heq
  rw [hs, directionLocalEquiv_mk]

theorem directionLocalEquiv_overlap (h : OrientedFlatAtlas M)
    (ei ej : DirectionChart M) (q : DirectionBundle h)
    (hqi : directionProj h q ∈ ei.val.source) (hqj : directionProj h q ∈ ej.val.source) :
    (directionLocalEquiv h ej ⟨q, hqj⟩).2 =
      (directionLocalEquiv h ei ⟨q, hqi⟩).2 +
        (flatChartMotion h ei.property ej.property (directionProj h q) hqi hqj).angle := by
  refine Quotient.inductionOn q ?_ hqi hqj
  intro u hi hj
  rcases u with ⟨ek, p, hp, θ⟩
  change p ∈ ei.val.source at hi
  change p ∈ ej.val.source at hj
  change (directionLocalEquiv h ej ⟨directionMk h ek p hp θ, by simpa using hj⟩).2 =
      (directionLocalEquiv h ei ⟨directionMk h ek p hp θ, by simpa using hi⟩).2 +
        (flatChartMotion h ei.property ej.property p hi hj).angle
  rw [directionLocalEquiv_mk_change h ek ej p hp hj θ,
    directionLocalEquiv_mk_change h ek ei p hp hi θ]
  rw [flatChartAngle_cocycle h ek.property ei.property ej.property p hp hi hj]
  abel

#print axioms Q32Legacy.flatChartMotion_self
#print axioms Q32Legacy.directionRel_refl
#print axioms Q32Legacy.directionRel_symm
#print axioms Q32Legacy.directionRel_trans
#print axioms Q32Legacy.directionSetoid
#print axioms Q32Legacy.DirectionBundle
#print axioms Q32Legacy.directionProj
#print axioms Q32Legacy.directionMk
#print axioms Q32Legacy.directionProj_mk
#print axioms Q32Legacy.directionRepresentative_mk_eq_iff
#print axioms Q32Legacy.directionMk_eq_iff
#print axioms Q32Legacy.directionLocalMk
#print axioms Q32Legacy.directionLocalMk_injective
#print axioms Q32Legacy.directionLocalMk_surjective
#print axioms Q32Legacy.directionLocalEquiv
#print axioms Q32Legacy.directionLocalEquiv_symm_apply
#print axioms Q32Legacy.directionLocalEquiv_base
#print axioms Q32Legacy.directionLocalEquiv_mk
#print axioms Q32Legacy.directionLocalEquiv_mk_change
#print axioms Q32Legacy.directionLocalEquiv_overlap

end Q32Legacy
