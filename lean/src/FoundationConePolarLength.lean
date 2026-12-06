import FoundationConeSector
import GeometryPathLength
import Q32Mathlib

/-! Real-time polar derivatives and preservation of the existing extended path length.
The angle is a real local lift. No global line-integral/variation theorem is asserted. -/

noncomputable section
open scoped ENNReal unitInterval

namespace Q32Legacy

/-- A polar curve using an actual real-valued local lift of the angle. -/
def conePolarCurve (r θ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (r t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)

theorem conePolarCurve_hasDerivAt {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (conePolarCurve r θ)
      (Complex.exp ((θ t : ℂ) * Complex.I) *
        ((r' : ℂ) + ((r t * θ' : ℝ) : ℂ) * Complex.I)) t := by
  have h := hr.ofReal_comp.mul ((hθ.ofReal_comp.mul_const Complex.I).cexp)
  convert h using 1 <;> first | rfl | (push_cast; ring)

theorem conePolarCurve_speed {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    ‖deriv (conePolarCurve r θ) t‖ =
      Real.sqrt (r'^2 + (r t)^2 * θ'^2) := by
  rw [(conePolarCurve_hasDerivAt hr hθ).deriv, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Isometries preserve the complete extended variation of an actual path, including ∞. -/
theorem pathELength_map_isometry {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {x y : α} (γ : Path x y) {f : α → β} (hf : Isometry f) :
    pathELength (γ.map hf.continuous) = pathELength γ := by
  unfold pathELength eVariationOn
  apply iSup_congr
  intro p
  apply Finset.sum_congr rfl
  intro i hi
  exact hf.edist_eq _ _

/-- Length is preserved by the actual local-model map from the cone sector to ℂ. -/
theorem coneSector_pathELength_map {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    {x y : coneSector a l u} (γ : Path x y) :
    pathELength (γ.map (coneSectorLocalModel_isometry l u hlt hw).continuous) =
      pathELength γ :=
  pathELength_map_isometry γ (coneSectorLocalModel_isometry l u hlt hw)

/-- Viewing a sector path as a path in the ambient cone preserves its length. -/
theorem coneSector_pathELength_subtype {a : ℝ} [Fact (0 < a)]
    {l u : ℝ} {x y : coneSector a l u} (γ : Path x y) :
    pathELength (γ.map (isometry_subtype_coe :
      Isometry (Subtype.val : coneSector a l u → ConeRaw a)).continuous) = pathELength γ :=
  pathELength_map_isometry γ isometry_subtype_coe

/-- The inverse of the actual sector isometry equivalence also preserves path length. -/
theorem coneSector_pathELength_inverse {a : ℝ} [Fact (0 < a)]
    (l u : ℝ) (hlt : l < u) (hw : u-l < min (a/2) Real.pi)
    {x y : conePlaneSector l u} (γ : Path x y) :
    pathELength (γ.map (coneSectorIsometryEquiv l u hlt hw).symm.isometry.continuous) =
      pathELength γ :=
  pathELength_map_isometry γ (coneSectorIsometryEquiv l u hlt hw).symm.isometry

#print axioms conePolarCurve
#print axioms conePolarCurve_hasDerivAt
#print axioms conePolarCurve_speed
#print axioms pathELength_map_isometry
#print axioms coneSector_pathELength_map
#print axioms coneSector_pathELength_subtype
#print axioms coneSector_pathELength_inverse

end Q32Legacy
