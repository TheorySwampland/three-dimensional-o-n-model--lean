module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the initial panel, all losses are polynomial in the input
radius. The exponent is independent of the comparison threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span rough)

variable {m d M R n : ℕ} {D : ℝ}

def reach (m d R : ℕ) : ℝ := 1+(combine R m:ℝ)+(span d:ℝ)*width m

theorem reach_pos (m d R : ℕ) : 0 < reach m d R := by unfold reach; positivity

theorem reach_bound (m : ℕ) (h : M ≤ R + span d*n) :
    1+(combine M m:ℝ) ≤ reach m d R*(1+n) := by
  have h₀ : (combine M m:ℝ) ≤ (combine (R+span d*n) m:ℝ) := Nat.cast_le.mpr
    (Ring.combine_mono m h)
  unfold reach
  unfold combine at h₀ ⊢
  push_cast at *
  linarith only [h₀, Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (span d)) (Nat.cast_nonneg (width m)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg n),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) R)
      (Nat.cast_nonneg (width m))) (Nat.cast_nonneg n)]

def initial (m d R a : ℕ) (D : ℝ) :=
  reach m d R ^ a * (Fibre.price d * (8*D*reach m d R^3)^d)

theorem initial_nonneg (m d R a : ℕ) (hD : 0 < D) : 0 ≤ initial m d R a D := by
  have := reach_pos m d R
  have := Fibre.price_nonneg d
  unfold initial
  positivity

theorem initial_bound (m a : ℕ) (hD : 0 < D) (h : M ≤ R + span d*n) :
    (1+(M:ℝ))^a * rough m d M D ≤ initial m d R a D * (1+n)^(a+3*d) := by
  have hp := reach_pos m d R
  have hf := Fibre.price_nonneg d
  have h₀ := reach_bound m h
  have h₁ := (add_le_add_right (Nat.cast_le.mpr (le_combine M m)) (1:ℝ)).trans h₀
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ a)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 3)
        (show 0 ≤ 8*D by positivity)) d) hf) (Ring.rough_nonneg m d M hD)
      (by positivity)).trans_eq ?_
  unfold initial
  rw [pow_add,pow_mul,mul_pow (reach m d R) _ a,mul_pow (reach m d R) _ 3,← mul_assoc (8*D),mul_pow (8*D*_) _ d]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual
end
