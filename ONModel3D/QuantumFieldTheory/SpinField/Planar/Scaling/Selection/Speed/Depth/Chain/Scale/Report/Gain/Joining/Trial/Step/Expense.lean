module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Integral
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponential clipping threshold leaves a cubic polynomial in the volume allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Real (exp)

private theorem majorant {N B : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B) :
    expense N N N (N/B^2) N (N/B^2) B ≤ 21*N^3/B := by
  have hN' := zero_lt_one.trans_le hN
  have hB' := zero_lt_one.trans_le hB
  have hn : N ≤ N^3 := le_self_pow₀ hN (by decide)
  have hn' : N^2 ≤ N^3 := pow_le_pow_right₀ hN (by decide)
  calc
    _ = (3*N^2+10*N^3)/B + (2*N^2+N+5*N^3)/B^2 := by
      unfold expense
      field_simp
      ring
    _ ≤ 13*N^3/B + 8*N^3/B^2 :=
      add_le_add (div_le_div_of_nonneg_right (by linarith only [hn']) hB'.le)
        (div_le_div_of_nonneg_right (by linarith only [hn,hn']) (sq_nonneg _))
    _ ≤ 13*N^3/B + 8*N^3/B :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hB' (le_self_pow₀ hB two_ne_zero))
    _ = _ := by ring

/-- Both box counts, the second moment, and the deterministic log
bound fit under N. The two errors decay at twice the rate retained here. -/
theorem expense_bound {n' n N C ε H E x : ℝ} (hN : 1 ≤ N) (hx : 0 ≤ x)
    (h₁ : 0 ≤ n') (h₂ : 0 ≤ n) (h₃ : 0 ≤ C) (h₄ : 0 ≤ ε) (h₅ : 0 ≤ E)
    (hn' : n' ≤ N) (hn : n ≤ N) (hC : C ≤ N) (hε : ε ≤ N*exp (-x))
    (hH : H ≤ N) (hE : E ≤ N*exp (-x)) :
    expense n' n C ε H E (exp (x/2)) ≤ 21*N^3*exp (-(x/2)) := by
  have he : N*exp (-x) = N/(exp (x/2))^2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,sq,← Real.exp_add,add_halves]
  rw [he] at hε hE
  rw [Real.exp_neg,← div_eq_mul_inv]
  refine le_trans ?_ (majorant hN (Real.one_le_exp_iff.mpr (div_nonneg hx zero_le_two)))
  unfold expense
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
