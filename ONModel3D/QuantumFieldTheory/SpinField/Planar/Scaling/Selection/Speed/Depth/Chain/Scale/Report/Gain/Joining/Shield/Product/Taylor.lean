module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the last pairing the high-complexity tail is balanced against
the cost of a bounded representative on the unchanged sample.
A geometric majorant sums the resulting coefficients uniformly in
the number of observed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp log)

namespace Letter

variable {a b C D p r : ℝ}

theorem cut_price (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hu : p ≤ 1) :
    ∃ M ≥ (0:ℝ), exp (-(a*M)) + exp (b*M)*p = 2*p^(a/(a+b)) := by
  let M := -log p/(a+b)
  have he : -(a*M) = log p * (a/(a+b)) := by unfold M; ring
  have hh : b*M + log p = -(a*M) := by
    have hx : (a+b)*M = -log p := mul_div_cancel₀ _ (by positivity : a+b ≠ 0)
    linarith only [hx]
  have hx : exp (b*M)*p = exp (-(a*M)) := by
    exact (congrArg (exp (b*M) * ·) (Real.exp_log hp).symm).trans
      ((Real.exp_add ..).symm.trans (congrArg exp hh))
  refine ⟨M,div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hu)) (by positivity),?_⟩
  rw [hx,he,Real.rpow_def_of_pos hp,two_mul]

def coefficient (C : ℝ) (n k : ℕ) :=
  (C*((n:ℝ)+k))^k / k.factorial

theorem coefficient_bound (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : exp (2*C*r) ≤ 3/2) (n k : ℕ) :
    coefficient C n k * r^k ≤ exp (2*C*r*n) * (3/4)^k := by
  let z := 2*C*r
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ = (z*((n:ℝ)+k))^k / k.factorial * (1/2:ℝ)^k := by
      rw [coefficient,div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_pow,← mul_pow]
      unfold z
      ring_nf
    _ ≤ exp (z*((n:ℝ)+k)) * (1/2:ℝ)^k :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) k)
        (by positivity)
    _ = exp (z*n) * (exp z * (1/2))^k := by
      rw [mul_add,Real.exp_add,Real.exp_mul_natCast z k,mul_pow,mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (Real.exp_pos _).le
      change exp z * (1/2) ≤ 3/4
      change exp z ≤ 3/2 at h
      linarith

variable {E : Type*} [NormedAddCommGroup E] {x : E} {f : ℕ → E} {n : ℕ}

theorem series_price (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (h : exp (2*C*r) ≤ 3/2) (hs : HasSum f x)
    (hf : ∀ k, ‖f k‖ ≤ D * (coefficient C n k * r^k)) :
    ‖x‖ ≤ 4*D*exp (2*C*r*n) := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  refine (hs.norm_le_of_bounded (hh.mul_left (D * exp (2*C*r*n))) ?_).trans_eq ?_
  · intro k
    rw [mul_assoc]
    exact (hf k).trans (mul_le_mul_of_nonneg_left (coefficient_bound hC hr h n k) hD)
  norm_num
  ring

theorem terminal_price (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hu : p ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (h : exp (2*C*r) ≤ 3/2) (hs : HasSum f x)
    (hf : ∀ M ≥ (0:ℝ), ∀ k, ‖f k‖ ≤ D * (exp (-(a*M)) + exp (b*M)*p) *
      (coefficient C n k * r^k)) :
    ‖x‖ ≤ 8*D*exp (2*C*r*n)*p^(a/(a+b)) := by
  obtain ⟨M,hM,he⟩ := cut_price ha hb hp hu
  refine (series_price hC (mul_nonneg hD (by positivity)) hr h hs (hf M hM)).trans_eq ?_
  rw [he]
  ring

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
