module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Input
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing a block scale and tuning the comparison.

The scale is selected using the coarse linear bound at zero. Once it
is fixed, the common domain and all higher derivative constants may
depend on it. The affine input estimate is `initial`. The trajectory
estimates are `Trajectory.quadratic` and `Trajectory.layers`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Filter Real
open scoped Topology

/-- First choose a scale using the exponent gap. The error constant and
the size of the common source interval can be chosen afterwards. -/
theorem scale {A d σ : ℝ} (ha : 0 ≤ A) (hσ : 0 < σ) (hd : σ < 2*d - 3) :
    ∀ᶠ b : ℝ in atTop, 1 < b ∧
      ∀ r C M₀ : ℝ, 0 < r → 0 ≤ C → 0 ≤ M₀ →
        ∃ M ≥ M₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Bounds r C (A*b^3 + 1) M (b ^ (-d)) (b ^ (-σ)) ε := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).const_mul (A+2)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 1, ht.eventually_lt_const zero_lt_one] with b hb he
  refine ⟨hb, ?_⟩
  intro r C M₀ hr hc hm
  have hb' : 0 < b := zero_lt_one.trans hb
  have hd' : 0 < d := by linarith
  have hu := rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hd')
  have hρ := rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hσ)
  refine available hr hc (by positivity) (by positivity) hu.le (by positivity) hρ.le ?_ hm
  calc
    _ ≤ (A+2)*b^3*(b ^ (-d))^2 :=
      mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ hb.le (n := 3)]) (sq_nonneg _)
    _ = (A+2)*b^(-(2*d - 3 - σ)) * b^(-σ) := by
      rw [mul_assoc, mul_assoc (A+2), ← rpow_mul_natCast hb'.le, ← rpow_natCast b 3,
        ← rpow_add hb', ← rpow_add hb']
      push_cast
      ring_nf
    _ < b^(-σ) := mul_lt_of_lt_one_left (by positivity) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
