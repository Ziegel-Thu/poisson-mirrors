import PoissonModel

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Classical
namespace Q32.PoissonModel

theorem translate_preimage_cell (z : Grid) :
    (fun x : Plane => gridShift z + x) ⁻¹' cell z = unitCell := by
  ext x
  simp only [Set.mem_preimage, cell, unitCell, Set.mem_setOf_eq, gridShift,
    Complex.add_re, Complex.add_im, Int.cast_zero, zero_add]
  constructor <;> intro h <;> rcases h with ⟨h1, h2, h3, h4⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem translated_localLaw (z : Grid) :
    Measure.map (fun x : Local => gridShift z + x.val) localLaw =
      (volume : Measure Plane).restrict (cell z) := by
  have ht : Measurable (fun x : Plane => gridShift z + x) := measurable_const.add measurable_id
  calc
    Measure.map (fun x : Local => gridShift z + x.val) localLaw =
        Measure.map (fun x : Plane => gridShift z + x)
          (Measure.map (Subtype.val : Local → Plane) localLaw) := by
            rw [Measure.map_map ht measurable_subtype_coe]
            rfl
    _ = (volume : Measure Plane).restrict (cell z) := by
      rw [localLaw_map, ← translate_preimage_cell z,
        ← Measure.restrict_map ht (cell_measurable z), map_add_left_eq_self]

theorem rawLaw_marked_point (μ : Measure Inclination) [IsProbabilityMeasure μ]
    (s : Slot) : Measure.map (fun ω => (point ω s, mark ω s)) (rawLaw μ) =
      ((volume : Measure Plane).restrict (cell s.1)).prod μ := by
  have hm : Measurable (fun x : Local => gridShift s.1 + x.val) :=
    measurable_const.add measurable_subtype_coe
  have hmp : Measurable (Prod.map (fun x : Local => gridShift s.1 + x.val)
      (id : Inclination → Inclination)) := (hm.comp measurable_fst).prodMk measurable_snd
  calc
    Measure.map (fun ω => (point ω s, mark ω s)) (rawLaw μ) =
      Measure.map (Prod.map (fun x : Local => gridShift s.1 + x.val) id)
        (candidateLaw μ) := by
          rw [← rawLaw_candidate μ s, Measure.map_map hmp (measurable_candidate s)]
          rfl
    _ = ((volume : Measure Plane).restrict (cell s.1)).prod μ := by
      rw [candidateLaw, ← Measure.map_prod_map localLaw μ hm measurable_id,
        translated_localLaw, Measure.map_id]

theorem rawLaw_marked_points_independent (μ : Measure Inclination)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun s ω => (point ω s, mark ω s)) (rawLaw μ) := by
  have h := (rawLaw_candidate_independent μ).comp
    (fun s (c : Candidate) => (gridShift s.1 + c.1.val, c.2))
    (fun _ => (measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd)
  exact h


#print axioms rawLaw_marked_point
#print axioms rawLaw_marked_points_independent
end Q32.PoissonModel
