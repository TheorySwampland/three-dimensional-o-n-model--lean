module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reverse series is absolutely convergent with a radius controlled by the analytic insertion price and width loss alone. -/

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

theorem count {G : Type} [NormedAddCommGroup G] (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hj : j ≤ n) (P : ℕ → G) (hp : ∀ i ≤ j, ‖P i‖ ≤ A*s^n) :
    ‖∑ i ∈ range (j+1), P i‖ ≤ A*(2*s)^n := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i hi =>
    hp i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_)
  rw [card_range,nsmul_eq_mul,mul_pow,mul_left_comm A]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.succ_le_succ hj)).trans
    (Start.geometric_count _)) (by positivity)

def rate (B : ℝ) (η θ : Wide) :=
  let c := Start.factor B (θ.val-η.val)
  2*(2*(exp (4*c)*(2*c)))

theorem rate_pos (hB : 1 ≤ B) (hr : η.val < θ.val) : 0 < rate B η θ := by
  have hc := one_pos.trans_le (Start.factor_one hB (sub_pos.mpr hr))
  unfold rate
  positivity

theorem reverse_bound (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : |t| ≤ s)
    (hx : ∀ l, ‖x l‖ ≤ A*s^l) (n : ℕ) :
    ‖h.reverse x t n‖ ≤ (A * e₀) * (s * rate B η θ)^n := by
  have hd := one_pos.trans_le h.reverseCost_one
  have hr : s * rate B η θ = 2*(2*(s * e₁ * (2*h.reverseCost))) := by
    unfold rate reverseCost
    ring
  rw [hr]
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,Finset.smul_sum]
  refine count (by positivity) (by positivity) le_rfl _ fun l hl => ?_
  exact count (by positivity) (by positivity) (Nat.sub_le n l) _ fun k hk =>
    h.term x t hA hs ht hx hl hk

theorem absolute (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : |t| ≤ s)
    (hx : ∀ l, ‖x l‖ ≤ A*s^l) (hr : s*rate B η θ < 1) :
    Summable fun n => ‖h.reverse x t n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.reverse_bound x t hA hs ht hx)
    ((summable_geometric_of_lt_one (mul_nonneg hs (rate_pos h.one h.room).le) hr).mul_left _)

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
