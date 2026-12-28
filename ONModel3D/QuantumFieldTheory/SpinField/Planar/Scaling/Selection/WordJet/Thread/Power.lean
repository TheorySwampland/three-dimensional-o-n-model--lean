module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Coefficient
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power savings from the drift of the two local density rows.
A fixed high moment of a sum of local sizes suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset PowerSeries Real

variable {R : Type*} [CommRing R] {N : RingSeminorm R}
    {r b t a : ℝ} {m n : ℕ}

theorem shrink_between (hr : 0 ≤ r) (ht : 0 ≤ t) (hb : 0 ≤ b) (hu : b ≤ 1) (hs : r ≤ b*t)
    {f : PowerSeries R} (hf : coeff 0 f = 1) :
    radius N m r (f-1) ≤ b * radius N m t f := by
  rw [radius_eq, radius_eq, sum_range_succ', sum_range_succ', abs_of_nonneg hr, abs_of_nonneg ht]
  simp only [map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, hf, sub_self, map_zero,
    add_zero, sub_zero, pow_zero, mul_one]
  rw [mul_add, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (mul_nonneg hb (apply_nonneg _ _))
  rw [mul_left_comm b]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr hs _).trans ?_) (apply_nonneg _ _)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hb hu (Nat.succ_ne_zero _)) (pow_nonneg ht _)

namespace Chain

def spread (v : Chain (PowerSeries R)) (N : RingSeminorm R) (n m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, (radius N m t (v.added i) + radius N m t (v.near i))

theorem spread_nonneg (v : Chain (PowerSeries R)) (N : RingSeminorm R) (n m : ℕ) (t : ℝ) :
    0 ≤ v.spread N n m t :=
  sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

theorem drift_spread {v : Chain (PowerSeries R)} (h : v.Normalized n)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hb : 0 ≤ b) (hu : b ≤ 1) (hs : r ≤ b*t) :
    v.drift (radius N m r) n ≤ b * v.spread N n m t := by
  rw [drift, spread, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_add]
  exact add_le_add (shrink_between hr ht hb hu hs (h i (mem_range.mp hi)).1)
    (shrink_between hr ht hb hu hs (h i (mem_range.mp hi)).2)

private theorem small_four (ha : 0 < a) (hu : a ≤ 1/256) :
    (4 * √a)^4 ≤ a := by
  rw [mul_pow, show (√a)^4 = a^2 by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_sqrt ha.le]]
  linarith only [mul_le_mul_of_nonneg_right hu ha.le]

/-- The original and shifted experiments use different radii but the
same orders of moments. The loss term is paid in the original measure
of the corresponding experiment. -/
theorem cost {Ω : Type*} {S : Finset Ω} {w : Ω → ℝ} {v : Ω → Chain (PowerSeries R)}
    {B : ℝ} {J : ℕ} (ha : 0 < a) (hu : a ≤ 1/256) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hs : r ≤ √a*t) (hb : 0 ≤ B) (hb' : B ≤ 4)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∀ x ∈ S, (v x).Normalized n)
    (hm : (∑ x ∈ S, w x * (v x).spread N n m t ^ (4*(J+1))) * a ≤ 1)
    (hl : ∑ x ∈ S, w x * (v x).loss (radius N m r) n ≤ a^J) :
    ∑ x ∈ S, w x * (v x).control (radius N m r) n (4*(J+1)) B ≤ 2 * a^J := by
  have hs' := sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ a ≤ 1^2 from ⟨zero_le_one, hu.trans (by norm_num)⟩)
  simp only [control, mul_add, sum_add_distrib, two_mul]
  refine add_le_add ?_ hl
  let d := 4*(J+1)
  calc
    _ ≤ ∑ x ∈ S, a^(J+1) * (w x * (v x).spread N n m t^d) := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hw x hx)
      have H := mul_le_mul hb' (drift_spread (N := N) (m := m) (hn x hx)
        hr ht (sqrt_nonneg a) hs' hs) ((v x).drift_nonneg _ _) (by norm_num)
      rw [← mul_assoc] at H
      refine (pow_le_pow_left₀ (mul_nonneg hb ((v x).drift_nonneg _ _)) H _).trans ?_
      rw [mul_pow, ← mul_add (4:ℕ) J 1, pow_mul (4 * √a)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (small_four ha hu) _)
        (pow_nonneg ((v x).spread_nonneg _ _ _ _) _)
    _ ≤ _ := by
      rw [← mul_sum, pow_succ, mul_right_comm, mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm (pow_nonneg ha.le J)

end Chain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
