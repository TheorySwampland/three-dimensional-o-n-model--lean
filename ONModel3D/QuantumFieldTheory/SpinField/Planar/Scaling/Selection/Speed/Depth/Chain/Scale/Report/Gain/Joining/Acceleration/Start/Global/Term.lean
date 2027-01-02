module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single normalized term loses one fixed exponential in the mesh budget. The small variable pays for the remaining orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

open Letter.Period.Magnetic.Initial (Tested)
namespace Bound
variable (h : Bound η θ h₀ B K)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

variable {A s : ℝ}
local notation "e₀" => exp (4*h.reverseCost*(h₀:ℝ))
local notation "e₁" => exp (4*h.reverseCost)

theorem exponential (n k : ℕ) :
    (4*h.reverseCost*(max n h₀ : ℕ))^k / k.factorial ≤ e₀ * e₁^n := by
  have hd := one_pos.trans_le h.reverseCost_one
  refine (Real.pow_div_factorial_le_exp (x := 4*h.reverseCost*(max n h₀ : ℕ))
    (by positivity) k).trans ?_
  rw [← Real.exp_mul_natCast,← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show max n h₀ ≤ h₀+n by omega))
    (by positivity)

theorem source (hs : 0 ≤ s) (ht : |t| ≤ s) (hx : ‖x l‖ ≤ A*s^l)
    (hl : l ≤ n) : |t|^(n-l) * ‖x l‖ ≤ A*s^n := by
  have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht (n-l))
    hx (norm_nonneg _) (pow_nonneg hs _)
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hl] at hh
  exact hh

theorem term (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : |t| ≤ s) (hx : ∀ l, ‖x l‖ ≤ A*s^l)
    (hl : l ≤ n) (hk : k ≤ n-l) :
    ‖t^(n-l) • sign k • h.terminal n k (h.history x n l k (n-l-k))‖ ≤
      (A * e₀) * (s * e₁ * (2*h.reverseCost))^n := by
  have hd := h.reverseCost_one
  have hd' := one_pos.trans_le hd
  have he := h.exponential n k
  have hu := source x t hs ht (hx l) hl
  have hb : (2*h.reverseCost)^(n-l-k) ≤ (2*h.reverseCost)^n :=
    pow_le_pow_right₀ (by linarith only [hd]) (by omega)
  rw [norm_smul,Real.norm_eq_abs,abs_pow,norm_smul,sign,Real.norm_eq_abs,abs_div,abs_pow,
    abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial),one_div]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((h.terminal_bound _ _ _).trans (h.history_bound x (by omega) l)) (by positivity))
    (by positivity)).trans ?_
  have hh := mul_le_mul (mul_le_mul he hu (by positivity) (by positivity))
    hb (by positivity) (by positivity)
  refine (le_of_eq ?_).trans (hh.trans_eq ?_) <;> simp only [mul_pow,div_eq_mul_inv] <;> ring

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
