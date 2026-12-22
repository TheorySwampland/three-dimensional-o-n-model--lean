module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Window

/-! Include the logarithm of the inverse harmonic measure in the initial cutoff. This permits fourth powers of the dyadic parameter in the size bound with a uniform geometric tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Real (exp log)

def loss (d b : ℝ) := d*b - log (1-exp (-(2*d)))

theorem loss_nonneg {d : ℝ} (hd : 0 < d) (hb : 0 ≤ b) : 0 ≤ loss d b := by
  have he : 0 < 1-exp (-(2*d)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact sub_nonneg.mpr ((Real.log_nonpos he.le (by linarith [Real.exp_pos (-(2*d))])).trans
    (mul_nonneg hd.le hb))

theorem geom (n : ℕ) : (n:ℝ) ≤ 4^n := by
  have hn := Nat.lt_two_pow_self (n := n)
  have ha := hn.le.trans (Nat.pow_le_pow_left (show 2 ≤ 4 from by decide) n)
  exact_mod_cast ha

theorem absorb (n : ℕ) :
    (256:ℝ)^n * exp (-exp (128 * 4^n)) ≤ 4^n * exp (-exp (4^n)) := by
  let a := (4:ℝ)^n
  have hu : 1 ≤ exp a := Real.one_le_exp (by positivity)
  have hh : exp a + 127*a ≤ exp (128*a) := by
    rw [show 128*a = a+127*a by ring,Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (127*a))
      (Real.exp_nonneg a),mul_le_mul_of_nonneg_right hu (show 0 ≤ a by positivity)]
  have hc : (n:ℝ) * log 64 ≤ 127*a := by
    have ha : (n:ℝ) ≤ a := geom n
    nlinarith only [ha,Nat.cast_nonneg (α := ℝ) n,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64))
        (Nat.cast_nonneg (α := ℝ) n)]
  rw [show (256:ℝ) = 4*64 by norm_num,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_log (show 0 < (64:ℝ)^n by positivity),Real.log_pow,← Real.exp_add]
  exact Real.exp_le_exp.mpr (show (n:ℝ)*log 64 + -exp (128*a) ≤ -exp a by linarith)

theorem harmonic {d : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (n : ℕ) :
    exp (128*4^n) ≤ exp (loss d b + 128*4^n) *
      (Real.sinh d / Real.sinh (d*(b+1))) := by
  have he : 0 < 1-exp (-(2*d)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hs : exp (-loss d b) = (1-exp (-(2*d))) * exp (-(d*b)) := by
    rw [loss,neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log he]
  have hh : exp (-loss d b) ≤ Real.sinh d / Real.sinh (d*(b+1)) :=
    hs.trans_le (angular_harmonic_exponent_lower hd hb)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _))
  rw [← Real.exp_add]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
