module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Bisect
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The dyadic chord estimate applied to a curve and then to its
increments gives the sharp factor two in the angular acceleration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open Real Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {h : ℝ}

theorem step_limit : Tendsto step atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall step_pos⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul (π / 2)
  rw [mul_zero] at ht
  exact ht

private theorem ratio_limit {v : E} (hd : HasDerivAt f v 0) :
    Tendsto (fun n => ‖inc f (step n) 0‖ / sin (step n)) atTop (𝓝 ‖v‖) := by
  have ht := hd.tendsto_slope_zero_right.norm.comp step_limit
  have hs := (hasDerivAt_sin 0).tendsto_slope_zero_right.comp step_limit
  have hh := ht.div hs (by simp)
  rw [cos_zero, div_one] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply, Function.comp_apply, inc, zero_add, sin_zero, sub_zero, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (step_pos n))]
  rw [mul_div_mul_left _ _ (inv_ne_zero (step_pos n).ne')]

theorem chord_le (hs : Stationary f) (hp : f π = f 0) {v : E} (hd : HasDerivAt f v 0)
    (n : ℕ) : ‖inc f (step n) 0‖ ≤ sin (step n) * ‖v‖ := by
  rw [mul_comm, ← div_le_iff₀ (sin_step_pos _)]
  exact ge_of_tendsto (ratio_limit hd) (eventually_ge_atTop n |>.mono fun _ h => ratio_mono hs hp h)

theorem quarter (hs : Stationary f) (hp : f π = f 0) {v : E}
    (hd : HasDerivAt f v 0) :
    ‖f (π / 2) - f 0‖ ≤ ‖v‖ := by
  simpa only [inc, zero_add, step_zero, sin_pi_div_two, one_mul] using chord_le hs hp hd 0

theorem increment_speed (hs : Stationary f) (hp : ∀ t, f (t + π) = f t)
    {v : ℝ → E} (hd : ∀ t, HasDerivAt f (v t) t) (n : ℕ) :
    2 * ‖inc f (step n) 0‖ ≤ ‖inc v (step n) 0‖ := by
  have hp' : f π = f 0 := by simpa only [zero_add] using hp 0
  have hi : inc f (step n) π = inc f (step n) 0 := by
    rw [inc, inc, add_comm π, hp, hp', zero_add]
  have hd' : HasDerivAt (inc f (step n)) (inc v (step n) 0) 0 :=
    ((hd _).comp_add_const 0 (step n)).sub (hd _)
  have ht := (second_inc hs hp' n).trans
    (chord_le (hs.increment _) hi hd' n)
  rw [mul_comm (2 : ℝ), mul_assoc] at ht
  exact le_of_mul_le_mul_left ht (sin_step_pos n)

theorem acceleration (hs : Stationary f) (hp : ∀ t, f (t + π) = f t)
    {v : ℝ → E} (hd : ∀ t, HasDerivAt f (v t) t) {a : E} (ha : HasDerivAt v a 0) :
    2 * ‖v 0‖ ≤ ‖a‖ := by
  refine le_of_tendsto_of_tendsto ((ratio_limit (hd 0)).const_mul 2)
    (ratio_limit ha) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (increment_speed hs hp hd n) (sin_step_pos n).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
