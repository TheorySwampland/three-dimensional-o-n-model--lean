module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Shell

/-! Maintain enough room for every possible chain of shell patches
and keep the target outside the shell at each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open Thermal.Ring

structure Reach (s N k : ℕ) (c y : Site) : Prop where
  room : ‖c‖ + k * (40 * (s:ℝ)) + s ≤ N
  far : k * (40 * (s:ℝ)) + s < ‖y - c‖

variable {s N k : ℕ} {c y : Site}

namespace Reach

theorem full (h : Reach s N k c y) : cube s c ⊆ box N := by
  intro x hx
  have hu := norm_le_norm_sub_add x c
  refine Critical.mem_box_norm.mpr ?_
  linarith only [hu, mem_cube.mp hx, h.room, show (0:ℝ) ≤ k * (40 * (s:ℝ)) by positivity]

theorem step (h : Reach s N (k+1) c y) (j : Face.Index 40) :
    Reach s N k (advance s c j) y := by
  have hl := next_le s c j
  obtain ⟨hr,hf⟩ := h
  rw [Nat.cast_add, Nat.cast_one] at hr hf
  constructor
  · linarith only [hr, hl, norm_le_norm_sub_add (advance s c j) c]
  · have hd := dist_triangle y (advance s c j) c
    simp only [dist_eq_norm] at hd
    linarith only [hf, hl, hd]

theorem beyond (h : Reach s N (k+1) c y) :
    ((40*s : ℕ) : ℝ) < ‖y - c‖ := by
  have hf := h.far
  rw [Nat.cast_add, Nat.cast_one] at hf
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hf, Nat.cast_nonneg (α := ℝ) s, show (0:ℝ) ≤ k * (40 * (s:ℝ)) by positivity]

theorem target {x : ↥(box N)} (h : Reach s N (k+1) c x.val) :
    Disjoint ({x} : Finset _) (inside s N c ∪ wall s N c) := by
  rw [inside_union]
  exact Finset.disjoint_singleton_left.mpr fun hx =>
    h.beyond.not_ge (mem_cube.mp (mem_block.mp hx))

theorem apart {x : ↥(box N)} (h : Reach s N k c x.val) :
    Disjoint (block s N c) ({x} : Finset _) := by
  refine Finset.disjoint_singleton_right.mpr fun hx => ?_
  have h₀ : (0:ℝ) ≤ k * (40 * (s:ℝ)) := by positivity
  exact h.far.not_ge ((mem_cube.mp (mem_block.mp hx)).trans (le_add_of_nonneg_left h₀))

theorem block_ne (h : Reach s N k c y) : (block s N c).Nonempty :=
  ⟨⟨c,h.full (centre_mem _ _)⟩,mem_block.mpr (centre_mem _ _)⟩

theorem wall_ne (hs : 1 ≤ s) (h : Reach s N (k+1) c y) : (wall s N c).Nonempty := by
  have he : ‖c + center s - c‖ = ((40*s : ℕ) : ℝ) := by
    rw [add_sub_cancel_left, center, Pi.norm_single, Int.norm_natCast]
  have hx : c + center s ∈ box N := by
    have hr := h.room
    rw [Nat.cast_add, Nat.cast_one] at hr
    rw [Nat.cast_mul, Nat.cast_ofNat] at he
    refine Critical.mem_box_norm.mpr ?_
    linarith only [hr,he,norm_le_norm_sub_add (c + center s) c,
      Nat.cast_nonneg (α := ℝ) s, show (0:ℝ) ≤ k * (40 * (s:ℝ)) by positivity]
  refine ⟨⟨_,hx⟩,Finset.mem_sdiff.mpr ⟨mem_block.mpr (mem_cube.mpr he.le), fun hi => ?_⟩⟩
  have hlt : ((40*s-1 : ℕ) : ℝ) < ((40*s : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  exact hlt.not_ge (he.symm.le.trans (mem_cube.mp (mem_block.mp hi)))

end Reach
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
