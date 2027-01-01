module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring

/-! Compare coarse increments with averages of unit increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Grid

open Finset Real

variable {f : ℕ → ℝ} {m h n l k N : ℕ} {a b d ε : ℝ}


theorem telescope (h n : ℕ) (f : ℕ → ℝ) :
    fwdDiff h f n = ∑ j ∈ range h, fwdDiff 1 f (n+j) := by
  simpa only [fwdDiff, Nat.add_assoc, Nat.add_zero] using
    (sum_range_sub (fun j => f (n+j)) h).symm

theorem commute (h m : ℕ) (f : ℕ → ℝ) :
    fwdDiff 1 ((fwdDiff h)^[m] f) = (fwdDiff h)^[m] (fwdDiff 1 f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext n
    simp only [fwdDiff, add_right_comm n 1 h]
    ring

theorem comparison (h n : ℕ)
    (hp : ∀ j ≤ n+m*h, |(fwdDiff 1)^[m] f j - a| ≤ ε) :
    |(fwdDiff h)^[m] f n - (h:ℝ)^m*a| ≤ (h:ℝ)^m*ε := by
  induction m generalizing f n with
  | zero => simpa using hp n (by simp)
  | succ m ih =>
    rw [Function.iterate_succ_apply', telescope, pow_succ', mul_assoc, mul_assoc]
    have hx (b : ℝ) : (h:ℝ) * b = ∑ _ ∈ range h, b := by simp
    rw [hx, hx, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
    rw [commute]
    refine ih (n+j) (f := fwdDiff 1 f) fun t ht => ?_
    simp only [Function.iterate_succ_apply] at hp
    apply hp
    rw [Nat.succ_mul]
    have := mem_range.mp hj
    omega

theorem coarse (hh : ∀ j ≤ l, |f (j*h)| ≤ d) (hn : n+m ≤ l) :
    |(fwdDiff h)^[m] f (n*h)| ≤ (2:ℝ)^m*d := by
  induction m generalizing n with
  | zero => simpa using hh n (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ← Nat.succ_mul]
    refine (abs_sub ..).trans ?_
    rw [pow_succ', mul_assoc, two_mul]
    exact add_le_add (ih (n := n+1) (by omega)) (ih (n := n) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Grid
end
