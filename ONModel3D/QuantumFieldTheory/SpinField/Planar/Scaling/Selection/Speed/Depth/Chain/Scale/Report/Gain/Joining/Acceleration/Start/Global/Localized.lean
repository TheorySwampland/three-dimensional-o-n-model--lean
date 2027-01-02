module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Radius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Charge the derivative factors to the time parameter alone. At and above the support size this leaves an exponential independent of the analytic direction. -/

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

namespace Bound
open Precision.Shuffle (advance splitAt coefficient sign)
variable (h : Bound η θ h₀ B K)
    (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)
    {A s : ℝ}

theorem individual (hn : h₀ ≤ n) (hl : l ≤ n) (hk : k ≤ n-l) :
    ‖t^(n-l) • sign k • h.terminal n k (h.history x n l k (n-l-k))‖ ≤
      (|t| * (4*h.reverseCost))^(n-l) * ‖x l‖ * (exp 1)^n := by
  have hd := one_pos.trans_le h.reverseCost_one
  have hh := h.history_bound x (k := k) (j := n-l-k) (n := n) (by omega) l
  rw [max_eq_left hn] at hh
  have hg := (h.terminal_bound n k (h.history x n l k (n-l-k))).trans (hh.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : 2*h.reverseCost ≤ 4*h.reverseCost) (n-l-k)) (by positivity)))
  have he : (n:ℝ)^k / k.factorial ≤ (exp 1)^n := by
    rw [← Real.exp_mul_natCast,one_mul]
    exact Real.pow_div_factorial_le_exp (x := (n:ℝ)) (by positivity) k
  rw [norm_smul,Real.norm_eq_abs,abs_pow,norm_smul,sign,Real.norm_eq_abs,abs_div,
    abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity))
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (|t| * (4*h.reverseCost))^(n-l) * ‖x l‖ from by positivity))
  have hgap : (4*h.reverseCost)^(n-l) =
      (4*h.reverseCost)^k * (4*h.reverseCost)^(n-l-k) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  rw [mul_pow (4*h.reverseCost) (n:ℝ),mul_pow |t|,hgap]
  ring

theorem individual_small (hs : 0 ≤ s) (ht : |t| * (4*h.reverseCost) ≤ s) (hx : ‖x l‖ ≤ A*s^l)
    (hn : h₀ ≤ n) (hl : l ≤ n) (hk : k ≤ n-l) :
    ‖t^(n-l) • sign k • h.terminal n k (h.history x n l k (n-l-k))‖ ≤
      A * (s * exp 1)^n := by
  have hd := one_pos.trans_le h.reverseCost_one
  refine (h.individual x t hn hl hk).trans ?_
  have hv := mul_le_mul (pow_le_pow_left₀ (by positivity) ht (n-l))
    hx (norm_nonneg _) (pow_nonneg hs _)
  rw [mul_left_comm (s^(n-l)) A,← pow_add,Nat.sub_add_cancel hl] at hv
  rw [mul_pow s,← mul_assoc A]
  exact mul_le_mul_of_nonneg_right hv (pow_nonneg (Real.exp_pos _).le _)

theorem localized (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : |t| * (4*h.reverseCost) ≤ s)
    (hx : ∀ l, ‖x l‖ ≤ A*s^l) (hn : h₀ ≤ n) :
    ‖h.reverse x t n‖ ≤ A * (2*(2*(s*exp 1)))^n := by
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,Finset.smul_sum]
  refine count hA (by positivity) le_rfl _ fun l hl => ?_
  exact count hA (by positivity) (Nat.sub_le n l) _ fun k hk =>
    h.individual_small x t hs ht (hx l) hn hl hk

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
