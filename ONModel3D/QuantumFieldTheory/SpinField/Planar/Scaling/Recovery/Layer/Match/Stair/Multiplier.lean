module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The change of units need only stay in a fixed positive
interval. In particular the matching estimate applies with a
single bound on all fixed coarse multipliers in such an interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open NonGaussian.Threshold (axial axial_pos)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Band.Tree (combine width_combine)
open Letter

def multiplier (ν : State) (m l : ℕ) (z : ℝ) :=
  z * Bump.scale ν l / Bump.scale ν (combine m l)

def allowance (C S : ℝ) := S^2 * C^2 * (C^2 * 3^2)

variable {ν : State} {α C S z : ℝ} {l m : ℕ}

theorem allowance_nonneg (C S : ℝ) : 0 ≤ allowance C S := by
  unfold allowance
  positivity

theorem multiplier_bound (g : Growth ν α C) (hl : 1 ≤ l)
    (hs : |multiplier ν m l z| ≤ S) :
    z^2 ≤ allowance C S * (axial ν l / axial ν (width m*l)) := by
  let L := combine m l
  let d := width m*l
  have hd : 1 ≤ d := Nat.mul_pos (width_pos m) hl
  have he : width L = width m * width l := (width_combine m l).trans (mul_comm _ _)
  have hr := bounded_ratio g hd
    (show d ≤ width L by
      rw [he]
      exact Nat.mul_le_mul_left _ (show l ≤ width l by unfold width; omega))
    (show width L ≤ 3*d by
      rw [he,show 3*d = width m*(3*l) from mul_left_comm ..]
      exact Nat.mul_le_mul_left _ (show width l ≤ 3*l by unfold width; omega))
  have h₁ := (scale_bounds g l).1
  have h₂ := (scale_bounds g L).2
  have h₃ : multiplier ν m l z ^ 2 ≤ S^2 := by
    rw [← sq_abs (multiplier ..)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h₄ := axial_pos g.free (width L)
  have h₅ := axial_pos g.free d
  have h₆ := axial_pos g.free l
  have h₇ := Bump.scale_pos g.free L
  have hp := g.constant_pos
  calc
    z^2 ≤ z^2 * (C * (Bump.scale ν l ^ 2 * axial ν l)) :=
      le_mul_of_one_le_right (sq_nonneg _) h₁
    _ = multiplier ν m l z ^ 2 * (Bump.scale ν L ^ 2 * axial ν (width L)) *
        (axial ν d / axial ν (width L)) * (C * (axial ν l / axial ν d)) := by
      change _ = (z * Bump.scale ν l / Bump.scale ν L)^2 * _ * _ * _
      field_simp
    _ ≤ S^2 * C * (C^2 * 3^2) * (C * (axial ν l / axial ν d)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul h₃ h₂ (by positivity) (sq_nonneg _)) hr
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold allowance d; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
