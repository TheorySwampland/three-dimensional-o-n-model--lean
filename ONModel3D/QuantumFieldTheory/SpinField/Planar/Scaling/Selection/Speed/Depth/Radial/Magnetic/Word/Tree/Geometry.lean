module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice
import Mathlib.Tactic.Linarith

/-! Quantitative separation of the rounded boxes. The constants are
uniform over diagrams growing with depth and over all center positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress
open QFTInfra.Foundation (Point radius)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}

structure Fits (R : Spacing) (T A : ℝ) (B : ℕ) (x : Data s) : Prop where
  clearance : 32 ≤ A
  finer : A^2 < (B:ℝ)
  small : R.val ≤ 1
  room : 2 ≤ R.val * A
  large : ∀ i, 8 ≤ entry R T B x i
  valid : Valid A B x

namespace Fits

variable (h : Fits R T A B x)
include h

theorem outer : 1 < A := lt_of_lt_of_le (by norm_num) h.clearance

theorem pos : 0 < B := Nat.cast_pos.mp ((sq_nonneg _).trans_lt h.finer)

theorem entry_pos (i : Branch s) : 0 < entry R T B x i := lt_of_lt_of_le (by decide) (h.large i)

theorem exit_pos (i : Branch s) : 0 < exitAt R T B x i :=
  (h.entry_pos i).trans_le (entry_exit h.pos R T x i)

theorem unit_le (i : Branch s) : (spacing T).val ≤ (spacing T).val * exitAt R T B x i :=
  le_mul_of_one_le_right (spacing T).property.le (Nat.one_le_cast.mpr (h.exit_pos i))

theorem last_le (i : Branch s) : (spacing T).val * exitAt R T B x i ≤ size B x (last i) :=
  (exit_le h.pos R T x i).trans (mul_le_of_le_one_left
    (positive (Nat.cast_pos.mpr h.pos) x _).le h.small)

theorem offset {i j : Branch s} (hj : j ∈ Forest.children A B x Finset.univ (some i)) :
    ‖anchor T x j - anchor T x i‖ + 4 * exitAt R T B x j + 1 ≤ (entry R T B x i : ℝ) := by
  have hm := Forest.child_margin h.outer h.finer hj
  have hd := (anchor_distance T x i j).1
  rw [dist_comm,dist_eq_norm] at hd
  have hB : (0:ℝ) < B := Nat.cast_pos.mpr h.pos
  have ha : 0 < A := zero_lt_one.trans h.outer
  have ht : 0 < (spacing T).val := (spacing T).property
  have hf : size B x (first i) / A ≤ R.val * size B x (first i) / 2 := by
    rw [div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right h.room (positive hB x (first i)).le]
  have hk := mul_le_mul_of_nonneg_right h.clearance (positive hB x (last j)).le
  have hl := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.large i)) ht.le
  rw [Nat.cast_ofNat] at hl
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hm,hd,hf,hk,hl,ht,h.last_le j,le_entry R T B x i,positive hB x (last j)]

theorem subset {i j : Branch s} (hj : j ∈ Forest.children A B x Finset.univ (some i)) :
    StatisticalMechanics.move (anchor T x j - anchor T x i) (box (4 * exitAt R T B x j)) ⊆
      box (entry R T B x i - 1) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
  rw [mem_box_norm,Nat.cast_sub (h.entry_pos i),Nat.cast_one]
  refine (norm_add_le (anchor T x j - anchor T x i) v).trans ?_
  have hv' := mem_box_norm.mp hv
  change ‖v‖ ≤ ((4 * exitAt R T B x j : ℕ) : ℝ) at hv'
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv'
  linarith only [h.offset hj,hv']

theorem siblings {p : Option (Branch s)} {i j : Branch s}
    (hi : i ∈ Forest.children A B x Finset.univ p) (hj : j ∈ Forest.children A B x Finset.univ p)
    (hij : i ≠ j) : 4 * (exitAt R T B x i : ℝ) + 4 * exitAt R T B x j <
      dist (anchor T x i) (anchor T x j) := by
  have hm := Forest.sibling_margin h.valid h.outer h.finer hi hj hij h.clearance h.clearance
  apply (mul_lt_mul_iff_right₀ (show 0 < (spacing T).val from (spacing T).property)).mp
  linarith only [hm,(anchor_distance T x i j).2,h.last_le i,h.last_le j,
    h.unit_le i,h.unit_le j,(show 0 < (spacing T).val from (spacing T).property)]

theorem disjoint (p : Option (Branch s)) (u : Site) :
    Set.PairwiseDisjoint (Forest.children A B x Finset.univ p : Set (Branch s))
      (fun i => StatisticalMechanics.move (anchor T x i - u) (box (4 * exitAt R T B x i))) := by
  intro i hi j hj hij
  apply Lattice.boxes_disjoint
  simpa only [dist_sub_right,Nat.cast_mul,Nat.cast_ofNat] using h.siblings hi hj hij

end Fits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
