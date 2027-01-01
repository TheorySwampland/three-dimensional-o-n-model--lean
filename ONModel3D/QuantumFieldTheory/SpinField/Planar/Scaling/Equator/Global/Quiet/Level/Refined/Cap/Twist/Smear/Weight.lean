module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Kernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Use unscaled physical modular time as the integration variable.
The scalar pairing is the same Gaussian test as in the strip law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}

def weight (n : ℕ) (z : ℂ) (t : ℝ) := (n:ℂ) * kernel (n*z) (((n:ℝ)*t:ℝ):ℂ)

theorem continuous_weight (n : ℕ) (z : ℂ) : Continuous (weight n z) := by
  unfold weight kernel
  fun_prop

theorem reverse (n : ℕ) (z : ℂ) (t : ℝ) :
    weight n (-z) (-t) = weight n z t := by
  unfold weight kernel
  push_cast
  congr 2
  ring

theorem weight_conj (n : ℕ) (z : ℂ) (t : ℝ) :
    conj (weight n z t) = weight n (conj z) t := by
  simp only [weight,kernel,map_mul,map_natCast,← Complex.exp_conj,map_neg,
    map_pow,map_sub,Complex.conj_ofReal]

theorem test_value (hn : 0 < n) (z : ℂ) (a : ℝ → ℂ) :
    (∫ t, weight n z t * a t) = test a n z := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (x : ℝ) := kernel (n*z) x * a (x/n)
  rw [test_eq a hn]
  calc
    _ = (n:ℝ) • (∫ t : ℝ, f ((n:ℝ)*t)) := by
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      dsimp only [f,weight]
      rw [mul_div_cancel_left₀ _ hp.ne',← Complex.coe_smul,Complex.ofReal_natCast,
        smul_eq_mul,mul_assoc]
    _ = _ := by
      rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hp),smul_inv_smul₀ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
