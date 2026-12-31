module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The readout rate is unchanged when the explicit coefficients
are bounded at the same geometric rate as the insertion kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}

open Acceleration.Start (count_bound collect_bound)
open Acceleration.Start.Recipe (rate rate_nonneg)

variable {R : Recipe V G H} {P : Inputs V G} {h : ℕ} {C : ℝ}

structure Cost (R : Recipe V G H) (P : Inputs V G) (h : ℕ) (C : ℝ) : Prop where
  operation : R.Cost h C
  initial : ∀ l i, ‖P l i‖ ≤ C^(h+l)*(2*C)^i

theorem Cost.term (hr : Cost R P h C) (hn : h ≤ n) (hl : l ≤ n) (hk : k ≤ n-l) :
    ‖term R P n l k‖ ≤ (rate C)^n := by
  have hc := hr.operation.one
  have hc' := zero_lt_one.trans_le hc
  have hb := cost (D := R.run n) (P := P l) (k := k) (m := n-l-k)
    (hr.operation.run n hn) (A := C^(h+l)) (by positivity) (fun i _ => hr.initial l i) (by omega)
  have he : (4*C*n)^k / k.factorial ≤ Real.exp (4*C)^n := by
    rw [← Real.exp_mul_natCast]
    exact Real.pow_div_factorial_le_exp (x := 4*C*n) (by positivity) k
  have hp : C^(h+l) ≤ (C^2)^n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hc (by omega)
  have hm : (2*C)^(n-l-k) ≤ (2*C)^n :=
    pow_le_pow_right₀ (by linarith only [hc]) (by omega)
  rw [Seed.term,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (Nat.cast_nonneg _),rate,mul_pow _ (2*C) n,mul_pow _ (C^2) n]
  refine le_trans (mul_le_mul_of_nonneg_left
    (((R.read n k).norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hr.operation.read n hn k (by omega))).trans hb))
    (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul he hp (by positivity) (by positivity))
    hm (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem Cost.bound (hr : Cost R P h C) (hn : h ≤ n) :
    ‖series R P n‖ ≤ (2*(2*rate C))^n := by
  have h₀ := rate_nonneg hr.operation.one
  refine collect_bound (by positivity) fun l hl => ?_
  exact count_bound h₀ (Nat.sub_le n l) _ fun _ hk => hr.term hn hl hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
