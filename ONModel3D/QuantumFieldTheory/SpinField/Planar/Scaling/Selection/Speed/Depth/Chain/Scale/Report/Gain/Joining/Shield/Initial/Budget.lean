module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Request
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Convert a bound proportional to the number of charged ancestors
into a simultaneous bound on every finite request. The upper cutoff
on the number of requests does not enter the selected margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Initial

open Real (exp)
open Physical.Cut (Request)

variable {D n : ℕ} {F B γ y r z : ℝ}

def cap (B r : ℝ) (n : ℕ) := B * exp (r * (n+1:ℝ))

def variation (B r : ℝ) (n : ℕ) := B*r*((n:ℝ)+1)*exp (r*((n:ℝ)+1))

theorem Margin.price (h : Margin D F B γ y r) (hz : 0 ≤ z) (hn : (n:ℝ)+1 ≤ F*z) :
    9*cap B r n*exp ((initialRate (y*r) D + y*r)*n)/y + variation B r n ≤
      γ * exp z := by
  have hr := h.radius
  have hB := h.bound
  have hF := h.factor
  have hy : 0 < y := zero_lt_one.trans_le h.positive
  have hi := multiplier_pos
  let u := initialRate (y*r) D + y*r
  have hu : 0 ≤ u := by unfold u initialRate; positivity
  have hh : (u+r)*((n:ℝ)+1) ≤ z/2 := by
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ u+r)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.slope hz).trans_eq (by ring)
  have ha : exp (r*((n:ℝ)+1)) * exp (u*n) ≤ exp (z/2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hu,hh])
  have hb : exp (r*((n:ℝ)+1)) ≤ exp (z/2) :=
    (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr (mul_nonneg hu (Nat.cast_nonneg _)))).trans ha
  have he : z * exp (z/2) ≤ 2 * exp z := by
    calc
      _ ≤ (2 * exp (z/2)) * exp (z/2) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (z/2)]) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add,add_halves]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total (Real.exp_pos z).le)
  rw [add_mul _ _ (exp z)]
  apply add_le_add
  · unfold cap
    calc
      _ = 9*B/y*(exp (r*((n:ℝ)+1)) * exp (u*n)) := by unfold u; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha.trans (Real.exp_le_exp.mpr (by linarith))) (by positivity)
  · unfold variation
    calc
      _ ≤ B*r*(F*z)*exp (z/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hb (by positivity) (by positivity)
      _ = B*r*F*(z*exp (z/2)) := by ring
      _ ≤ B*r*F*(2*exp z) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring

variable {T : Type} {M : Layout T} {I : Finset T} {a : ℕ} {c ε δ : ℝ}

def goal (c ε : ℝ) := min (c/8) (ε/32/8/exp 1)

theorem goal_pos (hc : 0 < c) (he : 0 < ε) : 0 < goal c ε := by
  unfold goal
  positivity

theorem capacity (h : Margin D F B (goal c ε) y r)
    (hi : Request M a c ε I δ) (hn : (n:ℝ)+1 ≤ F*I.card) :
    9*cap B r n*exp ((initialRate (y*r) D + y*r)*n)/y + variation B r n ≤ δ/8 := by
  refine (h.price (Nat.cast_nonneg _) hn).trans ?_
  cases hi with
  | batch _ sub _ _ _ _ =>
    have hg : 0 ≤ goal c ε := by
      have hy := zero_le_one.trans h.positive
      have := h.radius
      have := h.bound
      have := h.factor
      exact le_trans (by positivity) h.total
    exact (mul_le_mul (min_le_left _ _) (Real.exp_le_exp.mpr (Nat.cast_le.mpr (card_le_card sub)))
      (Real.exp_pos _).le (hg.trans (min_le_left _ _))).trans_eq (by ring)
  | single =>
    rw [card_singleton,Nat.cast_one]
    exact (le_div_iff₀ (Real.exp_pos _)).mp (min_le_right _ _)

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
