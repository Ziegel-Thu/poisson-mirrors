import FoundationFlatAtlas

/-! The two actual connected components of a disk with its real axis removed,
    and their images under the existing oriented rigid motions. -/

noncomputable section

open Set

namespace Q32Legacy

def lineDisk (R : ℝ) : Set ℂ := Metric.ball (0 : ℂ) R \ {z : ℂ | z.im = 0}
def upperHalfDisk (R : ℝ) : Set ℂ := Metric.ball (0 : ℂ) R ∩ {z : ℂ | 0 < z.im}
def lowerHalfDisk (R : ℝ) : Set ℂ := Metric.ball (0 : ℂ) R ∩ {z : ℂ | z.im < 0}

theorem upperHalfDisk_convex (R : ℝ) : Convex ℝ (upperHalfDisk R) :=
  (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

theorem lowerHalfDisk_convex (R : ℝ) : Convex ℝ (lowerHalfDisk R) :=
  (convex_ball _ _).inter (convex_halfSpace_im_lt 0)

theorem upperHalfDisk_nonempty (R : ℝ) (hR : 0 < R) : (upperHalfDisk R).Nonempty := by
  refine ⟨((R / 2 : ℝ) : ℂ) * Complex.I, ?_⟩
  have hp : 0 < R / 2 := half_pos hR
  have hr : R / 2 < R := half_lt_self hR
  simp [upperHalfDisk, Metric.mem_ball, dist_zero_right, abs_of_pos hR, hp, hr]

theorem lowerHalfDisk_nonempty (R : ℝ) (hR : 0 < R) : (lowerHalfDisk R).Nonempty := by
  refine ⟨((-R / 2 : ℝ) : ℂ) * Complex.I, ?_⟩
  have hp : 0 < R / 2 := half_pos hR
  have hn : -R / 2 < 0 := by linarith
  have hr : R / 2 < R := half_lt_self hR
  simp [lowerHalfDisk, Metric.mem_ball, dist_zero_right, abs_of_pos hR, hn, hr]

theorem upperHalfDisk_isConnected (R : ℝ) (hR : 0 < R) : IsConnected (upperHalfDisk R) :=
  (upperHalfDisk_convex R).isConnected (upperHalfDisk_nonempty R hR)

theorem lowerHalfDisk_isConnected (R : ℝ) (hR : 0 < R) : IsConnected (lowerHalfDisk R) :=
  (lowerHalfDisk_convex R).isConnected (lowerHalfDisk_nonempty R hR)

private theorem upper_subset_lineDisk (R : ℝ) : upperHalfDisk R ⊆ lineDisk R := by
  intro z hz
  exact ⟨hz.1, ne_of_gt hz.2⟩

private theorem lower_subset_lineDisk (R : ℝ) : lowerHalfDisk R ⊆ lineDisk R := by
  intro z hz
  exact ⟨hz.1, ne_of_lt hz.2⟩

theorem connectedComponentIn_lineDisk_upper (R : ℝ) (hR : 0 < R) (z : ℂ)
    (hz : z ∈ upperHalfDisk R) :
    connectedComponentIn (lineDisk R) z = upperHalfDisk R := by
  apply Subset.antisymm
  · intro w hw
    have hbase : z ∈ connectedComponentIn (lineDisk R) z :=
      mem_connectedComponentIn (upper_subset_lineDisk R hz)
    have hnotzero : ∀ x ∈ connectedComponentIn (lineDisk R) z, x.im ≠ 0 := by
      intro x hx
      exact (connectedComponentIn_subset _ _ hx).2
    have hpos : 0 < w.im :=
      isPreconnected_connectedComponentIn.lt_of_ne Complex.continuous_im.continuousOn
        hnotzero ⟨z, hbase, hz.2⟩ hw
    exact ⟨(connectedComponentIn_subset _ _ hw).1, hpos⟩
  · exact (upperHalfDisk_isConnected R hR).isPreconnected.subset_connectedComponentIn hz
      (upper_subset_lineDisk R)

theorem connectedComponentIn_lineDisk_lower (R : ℝ) (hR : 0 < R) (z : ℂ)
    (hz : z ∈ lowerHalfDisk R) :
    connectedComponentIn (lineDisk R) z = lowerHalfDisk R := by
  apply Subset.antisymm
  · intro w hw
    have hbase : z ∈ connectedComponentIn (lineDisk R) z :=
      mem_connectedComponentIn (lower_subset_lineDisk R hz)
    have hnotzero : ∀ x ∈ connectedComponentIn (lineDisk R) z, x.im ≠ 0 := by
      intro x hx
      exact (connectedComponentIn_subset _ _ hx).2
    have hneg : w.im < 0 :=
      isPreconnected_connectedComponentIn.gt_of_ne Complex.continuous_im.continuousOn
        hnotzero ⟨z, hbase, hz.2⟩ hw
    exact ⟨(connectedComponentIn_subset _ _ hw).1, hneg⟩
  · exact (lowerHalfDisk_isConnected R hR).isPreconnected.subset_connectedComponentIn hz
      (lower_subset_lineDisk R)

theorem connectedComponentIn_rigid_lineDisk_upper (g : OrientedRigidMotion)
    (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : z ∈ upperHalfDisk R) :
    connectedComponentIn (g.apply '' lineDisk R) (g.apply z) = g.apply '' upperHalfDisk R := by
  have h := (g.toIsometryEquiv.toHomeomorph.image_connectedComponentIn
    (upper_subset_lineDisk R hz)).symm
  change connectedComponentIn (g.apply '' lineDisk R) (g.apply z) =
    g.apply '' connectedComponentIn (lineDisk R) z at h
  rw [connectedComponentIn_lineDisk_upper R hR z hz] at h
  exact h

theorem connectedComponentIn_rigid_lineDisk_lower (g : OrientedRigidMotion)
    (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : z ∈ lowerHalfDisk R) :
    connectedComponentIn (g.apply '' lineDisk R) (g.apply z) = g.apply '' lowerHalfDisk R := by
  have h := (g.toIsometryEquiv.toHomeomorph.image_connectedComponentIn
    (lower_subset_lineDisk R hz)).symm
  change connectedComponentIn (g.apply '' lineDisk R) (g.apply z) =
    g.apply '' connectedComponentIn (lineDisk R) z at h
  rw [connectedComponentIn_lineDisk_lower R hR z hz] at h
  exact h

#print axioms Q32Legacy.lineDisk
#print axioms Q32Legacy.upperHalfDisk
#print axioms Q32Legacy.lowerHalfDisk
#print axioms Q32Legacy.upperHalfDisk_convex
#print axioms Q32Legacy.lowerHalfDisk_convex
#print axioms Q32Legacy.upperHalfDisk_nonempty
#print axioms Q32Legacy.lowerHalfDisk_nonempty
#print axioms Q32Legacy.upperHalfDisk_isConnected
#print axioms Q32Legacy.lowerHalfDisk_isConnected
#print axioms Q32Legacy.connectedComponentIn_lineDisk_upper
#print axioms Q32Legacy.connectedComponentIn_lineDisk_lower
#print axioms Q32Legacy.connectedComponentIn_rigid_lineDisk_upper
#print axioms Q32Legacy.connectedComponentIn_rigid_lineDisk_lower

end Q32Legacy
