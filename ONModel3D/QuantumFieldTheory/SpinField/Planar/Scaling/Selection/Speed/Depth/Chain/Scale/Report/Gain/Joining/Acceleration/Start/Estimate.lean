module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Recipe

/-! The factorial in the reverse Taylor formula absorbs the subdivision of the width. The resulting cost is geometric in the joint degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Recipe

variable {R : Recipe V G H} {C : ℝ} {h : ℕ}

structure Cost (R : Recipe V G H) (h : ℕ) (C : ℝ) : Prop where
  one : 1 ≤ C
  seed : ∀ l, ‖R.seed l‖ ≤ C^(h+l)
  run : ∀ n, h ≤ n → (R.run n).Expense n C
  read : ∀ n, h ≤ n → ∀ k ≤ n, ‖R.read n k‖ ≤ 1

def rate (C : ℝ) := Real.exp (4*C) * C^2 * (2*C)

theorem rate_nonneg (hc : 1 ≤ C) : 0 ≤ rate C := by
  have : 0 < C := one_pos.trans_le hc
  unfold rate
  positivity

private theorem factor (hc : 1 ≤ C) (hh : h ≤ n) (hl : l ≤ n) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * ((4*C*n)^k * C^(h+l) * (2*C)^(n-l-k)) ≤ (rate C)^n := by
  have hp : 0 < C := one_pos.trans_le hc
  have he : (4*C*n)^k / k.factorial ≤ (Real.exp (4*C))^n := by
    rw [← Real.exp_mul_natCast]
    exact Real.pow_div_factorial_le_exp (x := 4*C*n) (by positivity) k
  have ha : C^(h+l) ≤ (C^2)^n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hc (by omega)
  have hb : (2*C)^(n-l-k) ≤ (2*C)^n :=
    pow_le_pow_right₀ (by linarith only [hc]) (by omega)
  rw [rate,mul_pow _ (2*C) n,mul_pow _ (C^2) n]
  refine le_trans ?_ (mul_le_mul (mul_le_mul he ha (by positivity) (by positivity))
    hb (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem Cost.term_bound (a : R.Cost h C) (hn : h ≤ n) (hl : l ≤ n) (hk : k ≤ n-l) :
    ‖R.term n l k‖ ≤ (rate C)^n := by
  have hp : 0 < C := one_pos.trans_le a.one
  rw [term,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (Nat.cast_nonneg _),one_div]
  refine le_trans ?_ (factor a.one hn hl k)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine ((R.read n k).norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (a.read n hn k (by omega))).trans ?_)
  refine ((Operation.jet_bound (k := k) (m := n-l-k) (a.run n hn) (R.seed l) (by omega))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.seed l) (by positivity)) (by positivity)

theorem Cost.series_bound (a : R.Cost h C) (hn : h ≤ n) :
    ‖R.series n‖ ≤ (2*(2*rate C))^n := by
  have hc := rate_nonneg a.one
  refine collect_bound (by positivity) fun l hl => ?_
  exact count_bound hc (Nat.sub_le n l) _ fun k hk => a.term_bound hn hl hk

end Recipe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
