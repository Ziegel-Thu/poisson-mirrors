import Q32Mathlib

open MeasureTheory

noncomputable section

namespace Q32

-- Changing a measure-preserving proof, or changing an equal underlying map,
-- does not change the induced pullback.
private theorem pullback_congr
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → α} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f = g) (a : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving f hf a = Lp.compMeasurePreserving g hg a := by
  subst g
  rfl

private theorem pullback_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x) (a : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (Φ 0) (hΦ 0) a = a := by
  have h : Φ 0 = id := funext hzero
  calc
    _ = Lp.compMeasurePreserving id (MeasurePreserving.id μ) a :=
      pullback_congr μ (hΦ 0) (MeasurePreserving.id μ) h a
    _ = a := Lp.compMeasurePreserving_id_apply a

-- Pullbacks reverse composition. Commutativity of real time converts the
-- resulting reversed order back to the stated group law.
private theorem pullback_add
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
    (s t : ℝ) (a : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (Φ (s + t)) (hΦ (s + t)) a =
      Lp.compMeasurePreserving (Φ s) (hΦ s)
        (Lp.compMeasurePreserving (Φ t) (hΦ t) a) := by
  have h : Φ (s + t) = Φ t ∘ Φ s := by
    funext x
    simpa only [Function.comp_apply, add_comm s t] using hadd t s x
  calc
    _ = Lp.compMeasurePreserving (Φ t ∘ Φ s) ((hΦ t).comp (hΦ s)) a :=
      pullback_congr μ (hΦ (s + t)) ((hΦ t).comp (hΦ s)) h a
    _ = _ := Lp.compMeasurePreserving_comp_apply a (hΦ t) (hΦ s)

/-- The Koopman action on complex L², with negative time as the inverse. -/
noncomputable def koopmanL2Equiv
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
    (t : ℝ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (Φ t) (hΦ t))
    (Lp.compMeasurePreservingₗ ℂ (Φ (-t)) (hΦ (-t)))
    (by
      apply LinearMap.ext
      intro a
      change Lp.compMeasurePreserving (Φ t) (hΦ t)
        (Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t)) a) = a
      rw [← pullback_add μ Φ hΦ hadd t (-t), add_neg_cancel]
      exact pullback_zero μ Φ hΦ hzero a)
    (by
      apply LinearMap.ext
      intro a
      change Lp.compMeasurePreserving (Φ (-t)) (hΦ (-t))
        (Lp.compMeasurePreserving (Φ t) (hΦ t) a) = a
      rw [← pullback_add μ Φ hΦ hadd (-t) t, neg_add_cancel]
      exact pullback_zero μ Φ hΦ hzero a)

theorem koopmanL2Equiv_apply
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
    (t : ℝ) (a : Lp ℂ 2 μ) :
    koopmanL2Equiv μ Φ hΦ hzero hadd t a =
      Lp.compMeasurePreserving (Φ t) (hΦ t) a := by
  rfl

theorem koopmanL2Equiv_symm
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
    (t : ℝ) :
    (koopmanL2Equiv μ Φ hΦ hzero hadd t).symm =
      koopmanL2Equiv μ Φ hΦ hzero hadd (-t) := by
  ext a
  rfl

theorem koopmanL2Equiv_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x)) :
    koopmanL2Equiv μ Φ hΦ hzero hadd 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ) := by
  apply LinearIsometryEquiv.ext
  intro a
  exact pullback_zero μ Φ hΦ hzero a

theorem koopmanL2Equiv_add_apply
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Φ : ℝ → α → α) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x, Φ (s + t) x = Φ s (Φ t x))
    (s t : ℝ) (a : Lp ℂ 2 μ) :
    koopmanL2Equiv μ Φ hΦ hzero hadd (s + t) a =
      koopmanL2Equiv μ Φ hΦ hzero hadd s
        (koopmanL2Equiv μ Φ hΦ hzero hadd t a) := by
  exact pullback_add μ Φ hΦ hadd s t a

-- These are genuine instances on the target space, with no finiteness premise.
example {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    NormedSpace ℝ (Lp ℂ 2 μ) := inferInstance

example {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsScalarTower ℝ ℂ (Lp ℂ 2 μ) := inferInstance

end Q32

end

#print axioms Q32.koopmanL2Equiv
#print axioms Q32.koopmanL2Equiv_apply
#print axioms Q32.koopmanL2Equiv_symm
#print axioms Q32.koopmanL2Equiv_zero
#print axioms Q32.koopmanL2Equiv_add_apply
