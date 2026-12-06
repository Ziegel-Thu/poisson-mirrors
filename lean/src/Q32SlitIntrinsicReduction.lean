import Q32SlitPathTransport
import GeometryMirrorEndpoint

noncomputable section
open Set
open scoped NNReal ENNReal unitInterval
namespace Q32Legacy

local instance : Fact (0 < 2 * (2 * Real.pi)) := ⟨mul_pos two_pos Real.two_pi_pos⟩

abbrev Q32SlitOpenTrunc (r : ℝ) := {u : Q32SlitWedge // (coneRawRadius u.val : ℝ) < r}

variable (U : Set ℂ) [Fact (IsOpen U)] [Fact (IsConnected U)]
  (F : Q32SlitTransport) (g : OrientedRigidMotion) (R : ℝ)
  (hpatch : U ∩ Metric.ball (g.apply 0) R = g.apply '' slitDisk R)

include hpatch in
theorem q32_slitTransport_into_patch {u : Q32SlitWedge}
    (hu : (coneRawRadius u.val : ℝ) < R) :
    g.apply (F.chart u).val ∈ U := by
  have hmem : (F.chart u).val ∈ slitDisk R := by
    refine ⟨?_,(F.chart u).property⟩
    simpa [Metric.mem_ball,dist_zero_right,F.radius] using hu
  exact (show g.apply (F.chart u).val ∈ U ∩ Metric.ball (g.apply 0) R from
    hpatch ▸ ⟨_,hmem,rfl⟩).1

def q32SlitDomainPoint (hR : 0 < R) (u : Q32SlitOpenTrunc (R/4)) : U :=
  ⟨g.apply (F.chart u.val).val,
    q32_slitTransport_into_patch U F g R hpatch (u.property.trans (by linarith))⟩

def Q32SlitDistUpper (hR : 0 < R) : Prop :=
  ∀ u v : Q32SlitOpenTrunc (R/4),
    intrinsicEDist U (q32SlitDomainPoint U F g R hpatch hR u)
      (q32SlitDomainPoint U F g R hpatch hR v) ≤ edist u.val.val v.val.val

def Q32SlitDistLower (hR : 0 < R) : Prop :=
  ∀ u v : Q32SlitOpenTrunc (R/4), edist u.val.val v.val.val ≤
    intrinsicEDist U (q32SlitDomainPoint U F g R hpatch hR u)
      (q32SlitDomainPoint U F g R hpatch hR v)

/-- The true intrinsic-completion distance is checked on the full local
open wedge, with shortcuts through the ambient domain ruled out separately. -/
theorem q32_slit_completion_embedding (hR : 0 < R)
    (upper : Q32SlitDistUpper U F g R hpatch hR)
    (lower : Q32SlitDistLower U F g R hpatch hR) :
    Isometry (fun u : Q32SlitOpenTrunc (R/4) =>
      intrinsicCompletionInclusion U (IntrinsicDomain.mk (q32SlitDomainPoint U F g R hpatch hR u))) := by
  intro u v
  rw [(intrinsicCompletionInclusion_isometry U).edist_eq,intrinsicDomain_edist_eq]
  exact le_antisymm (upper u v) (lower u v)

#print axioms q32_slit_completion_embedding
end Q32Legacy
