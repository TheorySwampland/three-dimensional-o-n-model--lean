module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform cutoff for every generation of the angular tree.
The exterior test grows like a small negative power of the relative
width, while its residual absorbs a fixed polynomial loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open Real Set

variable {d b e t : ℝ}

/-- Select the cutoff before the relative strip width. -/
theorem cutoff (hd : 0 < d) (he : 0 < e) (hb : 0 ≤ b) :
    ∃ N : ℕ, d < N ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∃ T : ℝ, 2 ≤ T ∧
      t^(2*e)*T^d ≤ 2^d*t^e ∧ t^(-b)*T^(d-(N:ℝ)) ≤ 2^d*t^e := by
  let r := e/d
  have hr : 0 < r := div_pos he hd
  have heq : r*d = e := div_mul_cancel₀ _ hd.ne'
  obtain ⟨N,hN⟩ := exists_nat_gt ((b+2*e)/r)
  have hn := (div_lt_iff₀ hr).mp hN
  have hdN : d < (N:ℝ) := (mul_lt_mul_iff_left₀ hr).mp (by linarith only [hn,heq,he,hb])
  refine ⟨N,hdN,fun t ht => ?_⟩
  have hp := ht.1
  have hl : 1 ≤ t^(-r) := by
    rw [← rpow_zero t]
    exact rpow_le_rpow_of_exponent_ge hp ht.2 (neg_nonpos.mpr hr.le)
  refine ⟨2*t^(-r),le_mul_of_one_le_right (by norm_num) hl,?_,?_⟩
  · rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hp.le,
      mul_left_comm,← rpow_add hp,neg_mul,heq,show 2*e + -e = e by ring]
  rw [mul_rpow (by norm_num) (by positivity),← rpow_mul hp.le,mul_left_comm,← rpow_add hp]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (Nat.cast_nonneg _)))
    (rpow_le_rpow_of_exponent_ge hp ht.2 (by linarith only [heq,hn])) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
