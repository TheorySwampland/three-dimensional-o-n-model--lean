module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Occupied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same budget for a parent and any of its inputs.
All margins are measured in the units of the initial grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Geometry)
variable {m N i j : ℕ} {H r u δ : ℝ} {x y : Site}

local notation "b" => (width m : ℝ)


def cone (m N i j : ℕ) : Set Site :=
  {x | (width m : ℝ)^j*‖x‖ ≤ 2*((i:ℝ)+1)*(width m : ℝ)^(N/2)}

theorem cone_mono {i' : ℕ} (hi : i ≤ i') : cone m N i j ⊆ cone m N i' j := by
  intro x hx
  have hc : (i:ℝ) ≤ i' := by exact_mod_cast hi
  exact le_trans hx (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left hc _) zero_le_two) (by positivity))

theorem center_norm (m : ℕ) (y : Site) :
    ‖Block.center 0 m y‖ = (width m : ℝ)*‖y‖ := by
  have hz : Block.center 0 m 0 = 0 := by simp [Block.center]
  simpa only [hz,dist_zero_right,sub_zero] using Block.center_dist 0 m y 0

theorem cross (hj : j < N/2) (hd : dist x (Block.center 0 m y) ≤ 2*b) :
    (x ∈ cone m N i j → y ∈ cone m N (i+1) (j+1)) ∧
    (y ∈ cone m N i (j+1) → x ∈ cone m N (i+1) j) := by
  have hb : 1 ≤ b := by exact_mod_cast Block.width_pos m
  have hp := pow_le_pow_right₀ hb hj
  have h₁ := norm_sub_norm_le x (Block.center 0 m y)
  have h₂ := norm_sub_norm_le (Block.center 0 m y) x
  rw [← dist_eq_norm,center_norm] at h₁ h₂
  rw [dist_comm] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans hd) (pow_nonneg (zero_le_one.trans hb) j)
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans hd) (pow_nonneg (zero_le_one.trans hb) j)
  rw [pow_succ] at hp
  constructor <;> intro hx <;> simp only [cone,Set.mem_ofPred_eq,Nat.cast_add,
    Nat.cast_one,pow_succ] at hx ⊢ <;> linarith only [hx,hp,h₃,h₄]

theorem parent (hj : j < N/2) (hx : x ∈ cone m N i j) :
    Block.index 0 m x ∈ cone m N (i+1) (j+1) := by
  have hw : b = 2*m+1 := by simp [width]
  have hd := Block.tile_dist (Block.index_mem 0 m x)
  exact (cross hj (hd.trans (by linarith only [hw,Nat.cast_nonneg (α := ℝ) m]))).1 hx


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
