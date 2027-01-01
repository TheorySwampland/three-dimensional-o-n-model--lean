module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Label
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A circle around an interior center and containing the pole is read as the exterior of a reflected disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

def weight (b : ℝ) (d : ℂ) (t : ℝ) := b^2 / (t^2-‖delta b d‖^2)

def frame (c : ℂ) (b : ℝ) (σ : Bool) : Pencil := fun d t =>
  if σ then (c - weight b d t • delta b d,weight b d t*t) else (axis c b d,t)

theorem positive (hb : 0 < b) (ht : t ∈ band b) : 0 < t := by
  exact lt_trans (show 0 < lower b from by unfold lower; positivity) ht.1

theorem enclosed (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) :
    ‖delta b d‖ < t := by
  have hv := ht.1
  unfold lower at hv
  linarith only [delta_bound hb hd,hv,hb]

theorem strict (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) :
    0 < t^2 - ‖delta b d‖^2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (enclosed hb hd ht) (norm_nonneg _) two_ne_zero)

theorem weight_pos (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) :
    0 < weight b d t := div_pos (sq_pos_of_pos hb) (strict hb hd ht)

theorem identity (u v : ℂ) (hu : u ≠ 0) (ht : 0 < t^2-‖v‖^2) (b : ℝ) :
    let k := b^2/(t^2-‖v‖^2)
    ‖u‖^2 * (t^2 - ‖(b^2/‖u‖^2) • u - v‖^2) =
      (t^2-‖v‖^2) * (‖u+k • v‖^2 - (k*t)^2) := by
  have hn : 0 < ‖u‖^2 := by positivity
  intro k
  have hk : 0 ≤ k := div_nonneg (sq_nonneg _) ht.le
  rw [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hk]
  unfold k
  field_simp
  ring

theorem reflected (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) (c z : ℂ) :
    raw c b true d z < t ↔ (frame c b true d t).2 < dist z (frame c b true d t).1 := by
  have hk := weight_pos hb hd ht
  have hp := positive hb ht
  have hl := strict hb hd ht
  change raw c b true d z < t ↔ weight b d t*t < dist z (c-weight b d t • delta b d)
  by_cases he : z = c
  · subst z
    rw [raw,ite_eq_left ⟨rfl,rfl⟩,dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hk.le,
      mul_lt_mul_iff_right₀ hk]
    exact iff_of_false (not_lt.mpr ht.2) (enclosed hb hd ht).not_gt
  rw [raw,ite_eq_right (fun h => he h.2),← sq_lt_sq₀ dist_nonneg hp.le,
    ← sq_lt_sq₀ (mul_pos hk hp).le dist_nonneg]
  conv_lhs => rw [← sub_pos]
  conv_rhs => rw [← sub_pos]
  have hu := sub_ne_zero.mpr he
  have hn : 0 < ‖z-c‖^2 := by positivity
  have heq : move c b true z - axis c b d = (b^2/‖z-c‖^2) • (z-c) - delta b d := by
    change circle c b z - (c+delta b d) = _
    rw [circle,Corner.flip_eq,smul_smul,div_eq_mul_inv,add_sub_add_left_eq_sub]
  rw [← mul_pos_iff_of_pos_left hn,dist_eq_norm,heq,identity _ _ hu hl,
    mul_pos_iff_of_pos_left hl,dist_eq_norm,
    show z - (c-weight b d t • delta b d) = (z-c)+weight b d t • delta b d by abel]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
