module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Escape
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Boxes around a site, their neighbours and their size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open Directional (adjacent mem_adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry (mem_move_box dist_le_iff)

variable {x y z : Site} {d l : ℕ}

theorem mem_ball : y ∈ move x (box d) ↔ dist y x ≤ (d:ℝ) := by
  rw [mem_move_box, dist_le_iff]

theorem center_mem (x : Site) (d : ℕ) : x ∈ move x (box d) :=
  mem_ball.mpr (by rw [dist_self]; exact Nat.cast_nonneg d)

theorem ball_mono (x : Site) (h : d ≤ l) : move x (box d) ⊆ move x (box l) := fun _ hy =>
  mem_ball.mpr ((mem_ball.mp hy).trans (Nat.cast_le.mpr h))

theorem dist_adjacent (h : y ∈ adjacent x) : dist y x ≤ 1 := by
  rw [← Nat.cast_one, dist_le_iff]
  intro i
  obtain ⟨j, rfl | rfl⟩ := mem_adjacent.mp h <;> by_cases hij : i = j <;>
    simp [hij]

theorem adjacent_ball (x : Site) (d : ℕ) :
    ∀ y ∈ move x (box d), adjacent y ⊆ move x (box (d + 1)) := fun y hy z hz => by
  refine mem_ball.mpr ((dist_triangle z y x).trans ?_)
  push_cast
  linarith [dist_adjacent hz, mem_ball.mp hy]

theorem dist_of_notMem (h : y ∉ move x (box d)) : (d:ℝ) ≤ dist x y := by
  rw [mem_ball, not_le, dist_comm] at h
  exact h.le

theorem card_ball (x : Site) (d : ℕ) : ((move x (box d)).card : ℝ) = (2 * d + 1) ^ 3 := by
  rw [move, Finset.card_map, Pressure.box_card]
  push_cast
  ring

theorem card_ball_succ_le (x : Site) (hd : 1 ≤ d) :
    ((move x (box (d + 1))).card : ℝ) ≤ 125 * (d:ℝ) ^ 3 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [card_ball]
  push_cast
  calc (2 * ((d:ℝ) + 1) + 1) ^ 3 ≤ (5 * d) ^ 3 := by gcongr; linarith
    _ = _ := by ring

theorem one_le_card_ball (x : Site) (d : ℕ) : (1:ℝ) ≤ (move x (box d)).card := by
  exact_mod_cast Finset.card_pos.mpr ⟨x, center_mem x d⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
