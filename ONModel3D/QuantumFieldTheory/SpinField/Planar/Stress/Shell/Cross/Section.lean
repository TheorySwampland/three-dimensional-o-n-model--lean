module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Open

/-!
# The interior and the two transverse sections of the cross
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

open XY.Current (internalBonds mem_internal internal_mono)

variable {n w v m : ℕ} {X H : Observable} {ε c : ℝ}

variable {u : ℕ} {x : Site}

/-- The open region bounded by the six output sections. -/
def interior (u w : ℕ) := volume u w ∩ box (u + 4*w - 1)

theorem section_band {a : ℕ} (hx : x ∈ unionOf (slab u a a)) :
    x ∈ box (u + a) ∧ ((u + a : ℕ) : ℝ) ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ := mem_unionOf.mp hx
  refine ⟨slab_box hi, le_trans ?_ (norm_le_pi_norm x i.1)⟩
  rw [Int.norm_eq_abs]
  have he : coord i x ≤ |x i.1| := by
    unfold coord
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  simpa only [Int.cast_natCast, Int.cast_abs] using
    (Int.cast_le (R := ℝ)).mpr ((mem_slab.mp hi).1.trans he)

theorem cap_subset (hw : 1 ≤ w) : cap u w ⊆ volume u w := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_unionOf.mp hx
  exact slab_volume (by omega) le_rfl hi

theorem interior_clear (hw : 1 ≤ w) :
    interior u w ⊆ volume u w \ cap u w := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨h₁, fun h => ?_⟩
  have ha := (section_band h).2.trans (mem_box_norm.mp h₂)
  have hb : u + 8*w ≤ u + 4*w - 1 := by exact_mod_cast ha
  omega

theorem interior_separates (hw : 1 ≤ w) :
    Disjoint (interior u w) (unionOf (output u w)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have ha := (section_band hy).2.trans (mem_box_norm.mp (Finset.mem_inter.mp hx).2)
  have hb : u + 4*w ≤ u + 4*w - 1 := by exact_mod_cast ha
  omega

theorem interior_neighbors (hw : 1 ≤ w) :
    neighborhood (interior u w) ∩ volume u w ⊆ interior u w ∪ unionOf (output u w) := by
  intro x hx
  obtain ⟨hn, hv⟩ := Finset.mem_inter.mp hx
  by_cases hm : x ∈ box (u + 4*w - 1)
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hm⟩)
  refine Finset.mem_union_right _ ?_
  rcases Finset.mem_union.mp hv with hb | hb
  · exact (hm (Cut.box_subset (by omega) hb)).elim
  obtain ⟨i, hi⟩ := mem_unionOf.mp hb
  refine mem_unionOf.mpr ⟨i, mem_slab.mpr ⟨?_, ?_, (mem_slab.mp hi).2.2⟩⟩
  · by_contra! h
    have hh : x ∈ slab u 1 (4*w-1) i :=
      mem_slab.mpr ⟨(mem_slab.mp hi).1, by omega, (mem_slab.mp hi).2.2⟩
    exact hm (Cut.box_subset (by omega) (slab_box hh))
  · obtain ⟨y, hy, _, h⟩ := neighbor_step hn i
    have hy' := (coord_bounds i (Finset.mem_inter.mp hy).2).2
    omega

theorem cap_clear (hw : 1 ≤ w) :
    Disjoint (unionOf (output u w)) (cap u w) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have ha := (section_band hy).2.trans (mem_box_norm.mp (section_band hx).1)
  have hb : u + 8*w ≤ u + 4*w := by exact_mod_cast ha
  omega

theorem cap_cost (h : Frame n w) {p : ℕ} {A : ℝ} (hc : Costs n p A)
    (hp : p ≤ w) :
    Cost betaChi (volume (n/2) w) (unionOf (output (n/2) w)) (cap (n/2) w) A := by
  refine hc.bound _ _ _ (h.output_subset.trans h.ambient) fun x hx y hy hz => ?_
  have ha := gap_norm (section_band hy).2 (mem_box_norm.mp (section_band hx).1)
  have hb := (sub_le_iff_le_add.mp (ha.trans (mem_box_norm.mp hz)))
  have he : n/2 + 8*w ≤ p + (n/2 + 4*w) := by exact_mod_cast hb
  have := h.wide
  omega

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
