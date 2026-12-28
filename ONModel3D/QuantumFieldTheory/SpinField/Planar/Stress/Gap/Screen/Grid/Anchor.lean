module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Field
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Flattening the radial cutoff near the blocks carrying field

Only the values at the grid nodes are flattened. Their first
differences vanish in a buffered neighborhood of each active block.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

open Classical

structure Scale (r L R : ℕ) : Prop where
  pos : 0 < r
  small : 128*r ≤ L
  large : 64*L ≤ R

theorem Scale.block (h : Scale r L R) : 0 < L := by
  have := h.pos
  have := h.small
  omega

theorem Scale.radius (h : Scale r L R) : 0 < R := by
  have := h.block
  have := h.large
  omega

def anchor (L : ℕ) (S : Finset Site) (x : Site) : Site :=
  if h : ∃ i ∈ S, dist x (center L i) ≤ 12 * (L:ℝ) then center L h.choose else x

theorem anchor_dist (L : ℕ) (S : Finset Site) (x : Site) :
    dist x (anchor L S x) ≤ 12 * (L:ℝ) := by
  unfold anchor
  split
  · rename_i h
    exact h.choose_spec.2
  · rw [dist_self]
    positivity

theorem anchor_eq (hL : 0 < L) (hS : S ∈ states R L)
    (hj : j ∈ S) (hd : dist x (center L j) ≤ 12 * (L:ℝ)) :
    anchor L S x = center L j := by
  have h : ∃ i ∈ S, dist x (center L i) ≤ 12 * (L:ℝ) := ⟨j, hj, hd⟩
  rw [anchor, dite_eq_left h]
  apply congrArg (center L)
  by_contra hn
  have hh := separated hS h.choose_spec.1 hj hn hL
  have hdist := dist_triangle (center L h.choose) x (center L j)
  rw [dist_comm (center L h.choose) x] at hdist
  linarith [h.choose_spec.2, Nat.cast_nonneg (α := ℝ) L]

def level (R : ℕ) (x : Site) : ℝ :=
  min (max ((‖x‖ - 3 * R) / R) 0) 1

theorem level_bound (R : ℕ) (x : Site) :
    0 ≤ level R x ∧ level R x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem level_zero (h : ‖x‖ ≤ 3 * (R:ℝ)) : level R x = 0 := by
  rw [level, max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)),
    min_eq_left zero_le_one]

theorem level_one (hr : 0 < R) (h : 4 * (R:ℝ) ≤ ‖x‖) : level R x = 1 := by
  refine min_eq_right (le_max_of_le_left ?_)
  rw [le_div_iff₀ (by positivity : 0 < (R:ℝ))]
  linarith

theorem level_diff (R : ℕ) (x y : Site) :
    |level R x - level R y| ≤ dist x y / R := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R),
      dist_eq_norm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  · rw [sub_self, abs_zero]
    positivity

def mark (R L : ℕ) (S : Finset Site) (x : Site) := level R (anchor L S x)

theorem mark_far (L : ℕ) (S : Finset Site) (x : Site) :
    |‖x‖ - ‖anchor L S x‖| ≤ 12 * (L:ℝ) := by
  exact (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.trans_le (anchor_dist L S x))

theorem mark_near (h : ‖x‖ + 12 * (L:ℝ) ≤ 3 * R) : mark R L S x = 0 := by
  have hm := (abs_le.mp (mark_far L S x)).1
  exact level_zero (by linarith : ‖anchor L S x‖ ≤ 3 * (R:ℝ))

theorem mark_out (hr : 0 < R) (h : 4 * R + 12 * (L:ℝ) ≤ ‖x‖) : mark R L S x = 1 := by
  have hm := (abs_le.mp (mark_far L S x)).2
  exact level_one hr (by linarith : 4 * (R:ℝ) ≤ ‖anchor L S x‖)

theorem mark_diff (S : Finset Site) (R : ℕ) (h : dist x y ≤ L) :
    |mark R L S x - mark R L S y| ≤ 25 * L / (R:ℝ) := by
  refine (level_diff _ _ _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have h₁ := dist_triangle (anchor L S x) x (anchor L S y)
  have h₂ := dist_triangle x y (anchor L S y)
  rw [dist_comm (anchor L S x) x] at h₁
  linarith only [h₁, h₂, h, anchor_dist L S x, anchor_dist L S y]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
