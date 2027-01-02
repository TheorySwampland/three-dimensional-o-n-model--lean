module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Radius
import Mathlib.Tactic.Positivity

/-! At a fixed mesh every finite source is admissible on the same disk. Its degree and size enter only in the constant multiplying the majorant. -/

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

open Filter

def polynomial (x : ℕ → N (Surface.State I Z M m)) : Prop :=
  ∃ d, ∀ l, d < l → x l = 0

theorem envelope (hp : polynomial x) (hs : 0 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l, ‖x l‖ ≤ A*s^l := by
  obtain ⟨d,hd⟩ := hp
  refine ⟨∑ l ∈ range (d+1), ‖x l‖ / s^l,sum_nonneg fun i _ => by positivity,fun l => ?_⟩
  rcases le_or_gt l d with hl|hl
  · rw [← div_le_iff₀ (by positivity : 0 < s^l)]
    exact single_le_sum (f := fun l => ‖x l‖ / s^l) (fun i _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hl))
  rw [hd l hl,norm_zero]
  exact mul_nonneg (sum_nonneg fun i _ => by positivity) (pow_nonneg hs.le _)

theorem polynomial_absolute (hp : polynomial x) (ht : |t| * rate B η θ < 1) :
    Summable fun n => ‖h.reverse x t n‖ := by
  have hr := rate_pos h.one h.room
  obtain ⟨s,hs,hy⟩ := exists_between ((lt_div_iff₀ hr).mpr ht)
  have hs' := (abs_nonneg t).trans_lt hs
  obtain ⟨A,ha,hx⟩ := envelope x hp hs'
  exact h.absolute x t ha hs'.le hs.le hx ((lt_div_iff₀ hr).mp hy)

def value := ∑' n, h.reverse x t n

theorem polynomial_pair (hd : Natural η θ K) (hT : Scaled η θ T)
    (hv : Velocity η θ K T) (hp : polynomial x) (ht : |t| * rate B η θ < 1)
    {f : Table.Map W} (hf : HasSum (fun j => t^j • T η j) f)
    (ha : Summable fun j => ‖t^j • T η j‖) :
    HasSum (fun n => N.eval _ (x n) (T θ 0)) (N.eval _ (h.value x t) f) :=
  let hy := h.polynomial_absolute x t hp ht
  h.summable_pair x t hd hT hv hy.of_norm.hasSum hf hy ha

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
