module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.First
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound each reverse coefficient on its own support, charging the time scale before the source radius is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}
local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "L₀" => Kernel (Cell n) Unit M n
local notation "σ" => 1/(n:ℝ)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

open Real (exp)
variable {L : Cell n → Kernel (Cell n) Unit M n}
    (h : Bound a θ (Fintype.card (Cell n)) B (menu L))
    (g : Rule a θ B L) (hd : Natural a θ (menu L))
    (ha : M.loss ≤ a.val)
    (x : ℕ → N (Surface.State (Cell n) Unit M n)) (α : ℝ)
    {A : Finset (Cell n)} {j : ℕ} {C r δ : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r)
    (hx : ∀ l, ‖gate A (x l)‖ ≤ exp 1 * 2^A.card * (C*r)^l)
    (hg : ∀ l : ℕ, x l ∈ Activation.grade (fun w : Surface.State (Cell n) Unit M n => w.1.seen.card) l)

def basic (C : ℝ) := 2 * exp 1 * (2*(2*(C*exp 1)))

theorem basic_one (hC : 1 ≤ C) : 1 ≤ basic C := by
  have he := Real.one_le_exp (zero_le_one : (0:ℝ) ≤ 1)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two he)
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_mul_of_one_le_of_one_le hC he)))

theorem strip_bound (A : Finset Y) (μ : N W) :
    ‖strip ha A μ‖ ≤ ‖μ‖ := by
  have hh : ‖strip ha A‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Pressure.Convolution.Raw.Surface.erase_bound ha)).trans
        (slice_bound A))
  exact ((strip ha A).le_opNorm μ).trans (mul_le_of_le_one_left (norm_nonneg _) hh)

include g hd hC hr hx

theorem localized (hα : |α| * (4*h.reverseCost) ≤ r) (hj : A.card ≤ j) (hj' : 1 ≤ j) :
    ‖strip ha A (h.reverse x α j)‖ ≤ (basic C*r)^j := by
  let h₁ := h.restricted A (g.local_cost h.one A)
  have ht : |α| * (4*h₁.reverseCost) ≤ C*r :=
    hα.trans (le_mul_of_one_le_left hr hC)
  have h₀ := one_pos.trans_le hC
  have he : exp 1 * (2:ℝ)^A.card ≤ (2*exp 1)^j := by
    rw [mul_comm,mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ one_le_two hj)
      (le_self_pow₀ (Real.one_le_exp zero_le_one) (Nat.ne_of_gt hj')) (Real.exp_pos _).le (by positivity)
  have hb := h₁.localized (fun l => gate A (x l)) α (by positivity) (by positivity) ht hx hj
  have hs := h.projected A h₁ (g.outside A) x α hd j
  rw [strip,ContinuousLinearMap.comp_apply,hs]
  refine (strip_bound ha A _).trans (hb.trans ?_)
  rw [basic,mul_assoc (2*exp 1) _ r,mul_pow (2*exp 1)]
  exact mul_le_mul he (le_of_eq (congrArg (· ^ j) (by ring))) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
