module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Weight
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep one Gaussian factor for integrability and reserve the
remaining decay to pay for the norm of a growing probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}

def density (n : ℕ) (z : ℂ) (t : ℝ) :=
  (n:ℝ) * exp (2*‖(n:ℂ)*z‖^2) * exp (-(1/16)*t^2)

theorem nonnegative (n : ℕ) (z : ℂ) (t : ℝ) : 0 ≤ density n z t := by
  unfold density
  positivity

theorem integrable_density (n : ℕ) (z : ℂ) : Integrable (density n z) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/16)).const_mul _

theorem decay (n : ℕ) (z : ℂ) (t : ℝ) :
    ‖weight n z t‖ ≤ density n z t * exp (-(7/16)*t^2) := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn,weight,density]
  have hm : t^2 ≤ ((n:ℝ)*t)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast hn))
  rw [weight,norm_mul,Complex.norm_natCast,density,mul_assoc (n:ℝ),mul_assoc (n:ℝ),
    ← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((kernel_bound ..).trans
    (Real.exp_le_exp.mpr ?_)) (Nat.cast_nonneg n)
  rw [Complex.ofReal_im,Complex.ofReal_re]
  linarith only [hm]

theorem bound (n : ℕ) (z : ℂ) (t : ℝ) : ‖weight n z t‖ ≤ density n z t :=
  (decay n z t).trans (mul_le_of_le_one_right (nonnegative ..)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))

theorem integrable_weight (n : ℕ) (z : ℂ) : Integrable (weight n z) :=
  (integrable_density n z).mono' (continuous_weight n z).aestronglyMeasurable
    (.of_forall (bound n z))

theorem exterior (hL : 0 ≤ L) (ht : t ∉ Icc (-L) L) (n : ℕ) (z : ℂ) :
    ‖weight n z t‖ ≤ density n z t * exp (-(7/16)*L^2) := by
  have hh : L < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
  have h₂ := pow_le_pow_left₀ hL hh.le 2
  rw [sq_abs] at h₂
  exact (decay n z t).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [h₂])) (nonnegative ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
