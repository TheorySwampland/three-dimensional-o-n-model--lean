module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Vacancy
import Mathlib.Tactic.Positivity

/-! Sum the true support series and the singleton difference at fixed price. The degree threshold is applied before summation. -/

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

theorem geometric {E : Type} [NormedAddCommGroup E] {f : ℕ → E} {v : E}
    (hs : HasSum f v) (m : ℕ) {q c : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hc : 0 ≤ c) (hf : ∀ j, m ≤ j → ‖f j‖ ≤ c*q^j) :
    ‖v - ∑ j ∈ range m, f j‖ ≤ 2*(c*q^m) := by
  rw [← hasSum_nat_add_iff' m] at hs
  refine hs.norm_le_of_bounded (hasSum_geometric_two.mul_right _) fun j => ?_
  refine (hf _ (Nat.le_add_left _ _)).trans ?_
  rw [pow_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hq' _) (by positivity)

theorem sum_piece (hp : Bound.polynomial x) (ht : |α| * Bound.rate B a θ < 1) (A : Finset Y) :
    HasSum (fun l => strip ha A (h.reverse x α l)) (portionAt ha h α A x) :=
  (h.polynomial_absolute x α hp ht).of_norm.hasSum.mapL (strip ha A)

include g hd hC hr hx

theorem after_one (hp : Bound.polynomial x) (ht : |α| * Bound.rate B a θ < 1)
    (hs : |α| * (4*h.reverseCost) ≤ r) (hr' : basic C*r ≤ 1/2) (hA : A.card = 1) :
    ‖portionAt ha h α A x - portionAt ha h 0 A x -
      (strip ha A (h.reverse x α 1) - strip ha A (h.reverse x 0 1))‖ ≤ 4*(basic C*r)^2 := by
  have h₀ := one_pos.trans_le (basic_one hC)
  have h₁ := (sum_piece h ha x α hp ht A).sub
    (sum_piece h ha x 0 hp (by simp) A)
  have h₂ := geometric h₁ 2 (mul_nonneg h₀.le hr) hr' (by norm_num : (0:ℝ) ≤ 2)
    (fun j hj => (norm_sub_le ..).trans (by
      rw [two_mul ((basic C*r)^j)]
      exact add_le_add (localized h g hd ha x α hC hr hx hs (by omega) (by omega))
        (localized h g hd ha x 0 hC hr hx (by simpa) (by omega) (by omega))))
  simpa only [sum_range_succ,range_zero,sum_empty,zero_add,Bound.order_zero,sub_self,
    show (4:ℝ) = 2*2 by norm_num,mul_assoc] using h₂

include hg in
theorem after_many (hp : Bound.polynomial x) (ht : |α| * Bound.rate B a θ < 1)
    (hs : |α| * (4*h.reverseCost) ≤ r) (hr' : basic C*r ≤ 1/2) (hA : 2 ≤ A.card) :
    ‖portionAt ha h α A x‖ ≤ 2*(basic C*r)^A.card := by
  have h₀ := one_pos.trans_le (basic_one hC)
  have h₁ := geometric (sum_piece h ha x α hp ht A) A.card (mul_nonneg h₀.le hr)
    hr' zero_le_one (fun j hj => by
      rw [one_mul]
      exact localized h g hd ha x α hC hr hx hs hj (by omega))
  rw [sum_eq_zero (fun i hi => inactive h g ha x α hg (mem_range.mp hi)),sub_zero,one_mul] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
