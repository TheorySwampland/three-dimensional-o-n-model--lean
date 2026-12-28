module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bidirectional propagation of the letter displacement on a common window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {E : Type*} [NormedAddCommGroup E] {y : ℤ → E} {r a C ε δ : ℝ}

/-- The same estimate works in either direction, including a backward
step whose small relative error is charged at the farther endpoint. -/
private theorem outward {x z : E} {H t : ℝ} (hH : 0 ≤ H) (ht : 1 ≤ t)
    (hε : ε < 1) (hpay : 2 * ε * t ≤ t - 1)
    (hx : ‖x‖ ≤ H) (he : ‖z - x‖ ≤ ε * max ‖x‖ ‖z‖ + ε * (H*t)) :
    ‖z‖ ≤ H*t := by
  rcases le_total ‖z‖ ‖x‖ with hz | hz
  · exact (hz.trans hx).trans (le_mul_of_one_le_right hH ht)
  rw [max_eq_right hz] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hε)
  linarith only [hx, he, norm_le_norm_sub_add z x, mul_le_mul_of_nonneg_left hpay hH]

private theorem outward_exp {x z : E} {d e : ℝ} (hδ : 0 < δ)
    (hε' : ε < 1) (ht : 2 * ε * exp δ ≤ exp δ - 1)
    (ha : 0 ≤ a) (hc : 0 ≤ C) (he : e = d + 1)
    (hx : ‖x‖ ≤ C * a * exp (δ * d))
    (hz : ‖z - x‖ ≤ ε * max ‖x‖ ‖z‖ + ε * C * a * exp (δ * e)) :
    ‖z‖ ≤ C * a * exp (δ * e) := by
  subst e
  rw [mul_add, mul_one, Real.exp_add, ← mul_assoc]
  apply outward (by positivity) (Real.one_le_exp hδ.le) hε' ht hx
  apply hz.trans_eq
  rw [mul_add, mul_one, Real.exp_add]
  ring

/-- Propagation from the middle of a two-sided window. The width need
not be bounded by a function of the initial size. -/
theorem propagate (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < 1)
    (ht : 2 * ε * exp δ ≤ exp δ - 1) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (h₀ : ‖y 0‖ ≤ C * a)
    (hu : ∀ j : ℤ, (j.natAbs : ℝ) ≤ r →
      ‖y (j+1) - y j‖ ≤ ε * ‖y j‖ + ε * C * a * exp (δ * j.natAbs)) :
    ∀ j : ℤ, (j.natAbs : ℝ) ≤ r → ‖y j‖ ≤ C * a * exp (δ * j.natAbs) := by
  intro j
  induction j using Int.induction_on with
  | zero =>
    intro _
    simpa only [Int.natAbs_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using h₀
  | succ n ih =>
    intro hn
    have he : (((n:ℤ) + 1).natAbs : ℝ) = ((n:ℤ).natAbs : ℝ) + 1 := by
      exact_mod_cast (show ((n:ℤ) + 1).natAbs = (n:ℤ).natAbs + 1 by omega)
    have hne : ((n:ℤ).natAbs : ℝ) ≤ ((n:ℤ) + 1).natAbs := by linarith only [he]
    have hle := hne.trans hn
    refine outward_exp hδ hε' ht ha hc he (ih hle) ((hu n hle).trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hne hδ.le)) (by positivity))
  | pred n ih =>
    intro hn
    have he : ((-(n:ℤ) - 1).natAbs : ℝ) = ((-(n:ℤ)).natAbs : ℝ) + 1 := by
      exact_mod_cast (show (-(n:ℤ) - 1).natAbs = (-(n:ℤ)).natAbs + 1 by omega)
    have hle : ((-(n:ℤ)).natAbs : ℝ) ≤ r := by linarith only [hn, he]
    refine outward_exp hδ hε' ht ha hc he (ih hle) ?_
    have hb := hu (-(n:ℤ)-1) hn
    rw [sub_add_cancel, norm_sub_rev] at hb
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
