module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Price.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rescale the time discount only after the polynomial degree and the two independent decay rates have been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series

open Finset
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {m k N a b : ℕ} {D L c ε : ℝ}

open Meet.Green (discount discount_pos discount_one)

def scale (γ : ℝ) (a : ℕ) := γ / (a+1:ℝ)

theorem scale_pos {γ : ℝ} (h : 0 < γ) (a : ℕ) : 0 < scale γ a := by
  unfold scale
  positivity

theorem discount_power {γ : ℝ} (h : 0 < γ) (a : ℕ) (z : ℤ) :
    discount (scale γ a) z ^ a ≤ discount γ z := by
  rw [discount,discount,← Real.exp_natCast_mul,Real.exp_le_exp,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold scale
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem amplitude (hD : 1 ≤ D) (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) (z : ℤ)
    (N a : ℕ) :
    L*(1+(N:ℝ))^a*(D*discount (scale γ a) z)^a ≤
      L*D^a*(1+(N:ℝ))^a*discount γ z := by
  have h := zero_lt_one.trans_le hD
  rw [mul_pow,← mul_assoc]
  rw [mul_right_comm L]
  exact mul_le_mul_of_nonneg_left (discount_power hγ _ _) (by positivity)

theorem shrink {a b : ℝ} (hD : 1 ≤ D) (ha : c ≤ a) (hb : c ≤ b) (R N : ℕ) :
    D*exp (-(a*R)) + exp (-(b*N)) ≤ D*(exp (-(c*R)) + exp (-(c*N))) := by
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))) (zero_le_one.trans hD)) ?_
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg _)))).trans (le_mul_of_one_le_left (Real.exp_pos _).le hD)

def allowance (L D : ℝ) (a : ℕ) := L*D^a*D

theorem pay (hD : 1 ≤ D) (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) (z : ℤ)
    (N a : ℕ) :
    L*(1+(N:ℝ))^a*(D*discount (scale γ a) z)^a * D ≤
      allowance L D a*(1+(N:ℝ))^a*discount γ z := by
  have hh := mul_le_mul_of_nonneg_right (amplitude hD hL hγ z N a) (zero_le_one.trans hD)
  exact hh.trans_eq (by unfold allowance;ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
