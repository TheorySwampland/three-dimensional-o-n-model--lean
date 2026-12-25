module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Screen
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparison of powers, logarithms and exponentials at large orders, for the choice of the
parameters of the screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open Filter

/-- Powers with a constant factor. -/
theorem late_power (c : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ k : ℕ in atTop, c * (k:ℝ) ^ a ≤ (k:ℝ) ^ b := by
  have h1 := (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop c, eventually_ge_atTop 1] with k hk hk1
  have h2 : (0:ℝ) < k := by exact_mod_cast hk1
  have h3 : (k:ℝ) ^ b = (k:ℝ) ^ (b - a) * (k:ℝ) ^ a := by
    rw [← Real.rpow_add h2, sub_add_cancel]
  rw [h3]
  exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg h2.le _)

/-- The logarithm is smaller than every power. -/
theorem late_log (c : ℝ) {a : ℝ} (h : 0 < a) :
    ∀ᶠ k : ℕ in atTop, c * Real.log k ≤ (k:ℝ) ^ a := by
  have h1 := (isLittleO_log_rpow_atTop h).bound (c := (|c| + 1)⁻¹) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with k hk hk1
  have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have h3 := Real.log_nonneg h2
  have h4 : 0 ≤ (k:ℝ) ^ a := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg h4, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at hk
  nlinarith [le_abs_self c]

/-- An exponential beats every power. -/
theorem late_exponential (c a : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∀ᶠ k : ℕ in atTop, c * (k:ℝ) ^ a * Real.exp (-(k:ℝ) ^ t) ≤ Real.exp (-(k:ℝ) ^ s) := by
  filter_upwards [late_power 3 hst, late_log (3 * a) (hs.trans hst),
    late_power (3 * Real.log (|c| + 1)) (hs.trans hst), eventually_ge_atTop 1] with k h1 h2 h3 hk1
  have h4 : (0:ℝ) < k := by exact_mod_cast hk1
  have h5 : c * (k:ℝ) ^ a ≤ Real.exp (Real.log (|c| + 1) + a * Real.log k) := by
    rw [Real.exp_add, Real.exp_log (by positivity), mul_comm a, ← Real.rpow_def_of_pos h4]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (Real.rpow_nonneg h4.le _)
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.rpow_zero, mul_one] at h3
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
