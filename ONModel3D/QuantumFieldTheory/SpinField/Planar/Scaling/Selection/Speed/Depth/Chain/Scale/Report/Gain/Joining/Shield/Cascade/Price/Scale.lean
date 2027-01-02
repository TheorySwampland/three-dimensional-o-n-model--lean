module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Comparison
import Mathlib.Tactic.FieldSimp

/-! Reserve one power of the separation ratio for the two approximation errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured

open Finset Real
open scoped Classical

variable {x v γ χ t u z ε θ K P p D : ℝ} {m n r : ℕ}

def request (P χ : ℝ) := (P+1)/χ

theorem request_pos (hP : 0 < P) (hc : 0 < χ) : 0 < request P χ :=
  div_pos (by linarith only [hP]) hc

def slack (P t : ℝ) (n : ℕ) := (t^(-(P+1)))^n

theorem slack_pos (P : ℝ) (ht : 0 < t) (n : ℕ) : 0 < slack P t n :=
  pow_pos (Real.rpow_pos_of_pos ht _) _

theorem slack_le (hP : 0 < P) (ht : 1 ≤ t) (hn : m ≤ n) : slack P t n ≤ slack P t m :=
  pow_le_pow_of_le_one (Real.rpow_nonneg (zero_le_one.trans ht) _)
    (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith only [hP])) hn

theorem slack_compare (ht : 0 < t) (hc : 0 < χ)
    (hv : 0 ≤ v) (he : v ≤ t ^ (-(request P χ * (n:ℝ)))) :
    v^χ ≤ slack P t n := by
  refine (Real.rpow_le_rpow hv he hc.le).trans_eq ?_
  rw [slack,← Real.rpow_mul ht.le,← Real.rpow_mul_natCast ht.le]
  congr 1
  unfold request
  field_simp

theorem slack_three (ht : 100 ≤ t) (hn : 1 ≤ n) (P : ℝ) :
    3 * slack P t n ≤ (t ^ (-P)) ^ n := by
  have ht₀ : 0 < t := by linarith only [ht]
  have h₁ : 3 ≤ t^n :=
    (by linarith only [ht] : 3 ≤ t).trans (le_self_pow₀ (by linarith only [ht]) (by omega))
  refine (mul_le_mul_of_nonneg_right h₁ (slack_pos P ht₀ n).le).trans_eq ?_
  rw [slack,← mul_pow]
  congr 1
  calc
    t * t ^ (-(P+1)) = t ^ (1:ℝ) * t ^ (-(P+1)) := by rw [Real.rpow_one]
    _ = t ^ (-P) := by rw [← Real.rpow_add ht₀]; congr 1; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured
end
