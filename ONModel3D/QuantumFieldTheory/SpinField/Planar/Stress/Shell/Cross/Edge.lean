module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Cut

/-!
# Nearest-neighbor exits from the cross

A site of the central cube can leave only through the face normal to
the step. Every such first step is in the corresponding arm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)


open XY.Current (internalBonds mem_internal)
variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

/-- A single step can change at most one coordinate. -/
structure Step (x y : Site) : Prop where
  bound : ∀ k, x k - 1 ≤ y k ∧ y k ≤ x k + 1
  axis : ∃ k, ∀ j ≠ k, y j = x j

theorem Step.flip (h : Step x y) : Step y x := by
  obtain ⟨k, hk⟩ := h.axis
  exact ⟨fun j => by have h' := h.bound j; omega, k, fun j hj => (hk j hj).symm⟩

theorem bond_step (z : LatticeBond) : Step z.1 (target z) := by
  refine ⟨fun k => ?_, z.2, fun j h => ?_⟩
  · simp only [target, Pi.add_apply, Pi.single_apply]
    split <;> omega
  · simp [target, h]

theorem Step.axis_step (h : Step x y) (i : Arm) :
    coord i x - 1 ≤ coord i y ∧ coord i y ≤ coord i x + 1 := by
  have hh := h.bound i.1
  unfold coord
  split <;> omega

theorem Step.in_box (h : Step x y) (hx : x ∈ box u) : y ∈ box (u+1) := by
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
  have hu := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx k)
  have hk := h.bound k
  omega

theorem Step.enters (h : Step x y) (hw : 0 < w) (hx : x ∈ box u) : y ∈ volume u w := by
  obtain ⟨k, hk⟩ := h.axis
  have ht (j : Fin 3) (hj : j ≠ k) : |y j| ≤ (u : ℤ) := by
    rw [hk j hj, abs_le]
    exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
  have hm := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (h.in_box hx) k)
  by_cases hp : (u : ℤ) < y k
  · refine slab_volume (i := (k, true)) (a := 1) (b := 1)
      le_rfl (by omega) (mem_slab.mpr ⟨?_, ?_, ht⟩) <;> simp [coord] <;> omega
  by_cases hn : y k < -(u : ℤ)
  · refine slab_volume (i := (k, false)) (a := 1) (b := 1)
      le_rfl (by omega) (mem_slab.mpr ⟨?_, ?_, ht⟩) <;> simp [coord] <;> omega
  refine Finset.mem_union_left _ <| Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  by_cases hj : j = k
  · subst j
    omega
  exact abs_le.mp (ht j hj)

theorem exit_arm (h : Step x y) (hw : 0 < w) (hx : x ∈ volume u w)
    (hy : y ∉ volume u w) : ∃ i, x ∈ slab u 1 (8*w) i := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (hy (h.enters hw hx)).elim
  exact mem_unionOf.mp hx

theorem cut_cases {V : Finset Site} {z : LatticeBond} (hz : z ∈ Delete.cut V) :
    z.1 ∈ V ∧ target z ∉ V ∨ target z ∈ V ∧ z.1 ∉ V := by
  obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hz
  rw [mem_incident] at ha
  rw [mem_internal] at hb
  tauto

theorem volume_box : volume u w ⊆ box (u + 8*w) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Cut.box_subset (by omega) hx
  obtain ⟨_, h⟩ := mem_unionOf.mp hx
  exact slab_box h

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
