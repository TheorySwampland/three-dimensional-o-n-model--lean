module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Push.Plan
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! The first window stays at least one window radius from the entire
enlarged probe region. Its admissibility is independent of how small
the later cutoff between opposite probes is chosen. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open QFTInfra.Foundation
open Collision.Evolution (Budget Fits Safe)
open Collision.Ring (Stack Profile factor)
open Pole (remote)

variable {ν : State} {z : UnitFn} {Δ C M : ℝ} {W : Peak.Windows} {R δ t : ℝ}

theorem base_profile (W : Peak.Windows) (hC : 256 ≤ C) (hc : factor Δ W.r ≤ C) :
    Profile Δ C W.r W.first :=
  Ring.window_profile W.pos W.pos hc
    (le_mul_of_one_le_left (Ring.factor_pos Δ W.pos).le ((by norm_num : (1:ℝ) ≤ 256).trans hC)) W.f

theorem absolute_base (W : Peak.Windows) (t : ℝ) : (base W t).absolute = base W |t| := by
  unfold base Stack.absolute Stack.push
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Fin.elim0 j

theorem base_total (W : Peak.Windows) (t M : ℝ) : (base W t).total M = M * |t| := by
  rw [base, Stack.push_total, Stack.empty_total, add_zero]

private theorem base_dist (hr : 10 ≤ R) {x y : Point 2} (hx : x ∈ region W R)
    (hy : y ∈ W.first.region) : W.r ≤ dist x y := by
  rw [dist_comm]
  rcases hx with hx | hx
  · have ha := W.apart y hy W.g (Metric.mem_closedBall_self (mul_nonneg zero_le_two W.pos.le))
    change dist x W.g ≤ 3*W.r at hx
    linarith only [ha, hx, dist_triangle y x W.g]
  · change dist x (remote R) ≤ 2*W.r at hx
    have hy' := (W.safe y (Or.inl hy)).2.2
    have hd := dist_triangle 0 y (remote R)
    rw [dist_zero_left, dist_zero_left] at hd
    linarith only [hr, W.small, Pole.le_remote R, hx, hy', hd, dist_triangle y x (remote R)]

private theorem base_safe (hδ : 0 < δ) (hr : 10 ≤ R) :
    Safe (band W R hδ) W.r W.first where
  apart x hx y hy := by linarith only [W.pos, base_dist hr hx hy]
  band x hx := by
    have he := W.safe x (Or.inl hx)
    constructor <;> linarith only [W.pos, he.1, he.2.1]
  away x hx y hy := by
    change min W.r δ / 2 ≤ dist x y
    linarith only [W.pos, min_le_left W.r δ, base_dist hr hx hy]

theorem base_fits {Q : Budget ν z Δ} (hδ : 0 < δ) (hr : 10 ≤ R)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) (ht : Q.M * |t| ≤ 1/16) :
    Fits Q (band W R hδ) (base W t) := by
  refine (Fits.empty Q _).push (base_profile W Q.large hc) (base_safe hδ hr)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ht ?_
  rw [Stack.empty_total, add_zero]
  exact ht.trans ((by norm_num : (1:ℝ)/16 ≤ 1).trans hQ)

theorem large_budget (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hM : Ring.Capacity ν z Δ C M) (hC : 256 ≤ C) (T : ℝ) :
    ∃ Q : Budget ν z Δ, Q.C = C ∧ Q.M = M ∧ Q.T = 1 + M * |T| + M * |T| := by
  have hm := mul_nonneg hM.1.le (abs_nonneg T)
  exact Evolution.budget h hg hC hM (add_nonneg (add_nonneg zero_le_one hm) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
