module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Count
import Mathlib.Tactic.Linarith

/-! The singleton displacement at first order is quadratic on the chosen disk. Below its cardinality every support is absent. -/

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

include g hd hC hx in
theorem single_error (hα : |α| * (4*h.reverseCost) ≤ r^2) (hA : A.card = 1) :
    ‖strip ha A (h.reverse x α 1) - strip ha A (h.reverse x 0 1)‖ ≤ (basic C*r)^2 := by
  let h₁ := h.restricted A (g.local_cost h.one A)
  have hx₀ : ‖gate A (x 0)‖ ≤ exp 1 * 2 := by
    simpa only [hA,pow_one,pow_zero,mul_one] using hx 0
  have h₀ : |α| * (4*h₁.reverseCost) ≤ r^2 := hα
  have hb := h₁.order_one_bound (fun l => gate A (x l)) α (sq_nonneg _) h₀ hx₀ hA.le
  have hh : exp 1 * 2 * exp 1 ≤ basic C := by
    have hc := one_pos.trans_le hC
    rw [basic]
    refine le_trans (le_of_eq (by ring :
      exp 1 * 2 * exp 1 = 2 * exp 1 * (1 * exp 1))) ?_
    exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc,← mul_assoc]; gcongr; linarith) (by positivity)
  have hs : ∀ t, slice A (h.reverse x t 1) =
      slice A (h₁.reverse (fun l => gate A (x l)) t 1) :=
    fun t => h.projected A h₁ (g.outside A) x t hd 1
  rw [← map_sub,strip,ContinuousLinearMap.comp_apply,map_sub,hs,hs,← map_sub]
  refine (strip_bound ha A _).trans (hb.trans ?_)
  rw [mul_pow, mul_comm (r^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ (basic_one hC) two_ne_zero)) (sq_nonneg _)

include g hg in
theorem inactive (hj : j < A.card) : strip ha A (h.reverse x α j) = 0 := by
  let hl := h.operation_local used (menu_grade L g.visited) j
  rw [strip,ContinuousLinearMap.comp_apply,below A h x α hl hg hj,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
