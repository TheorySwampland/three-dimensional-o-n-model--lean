module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the prediction exponent from the public clearance before
specifying either source. It absorbs all terminal and per-level costs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trials

open Filter Equator.Window.Ramp.Budget.Plan Equator.Window.Ramp.Budget.Plan.Scale

variable {α N u : ℝ} {J : ℕ} (a : Reserve α J)

theorem gate (hN : 0 < N) (hu : ((N^(a.γ/8))⁻¹)^8 ≤ u) :
    1/u ≤ N^a.γ := by
  have he : ((N^(a.γ/8))⁻¹)^8 = (N^a.γ)⁻¹ := by
    rw [inv_pow,← Real.rpow_mul_natCast hN.le,
      show (a.γ/8)*(↑(8:ℕ):ℝ) = a.γ by push_cast; ring]
  rw [he] at hu
  rw [one_div]
  exact (inv_anti₀ (by positivity) hu).trans_eq (inv_inv _)

theorem total (A : ℝ) :
    ∀ᶠ N : ℝ in atTop, (1+(117649*(J:ℝ)+343)+A)*N^(-epsilon α) ≤
      ((N^(a.γ/8))⁻¹)^2 := by
  have hp : 0 < epsilon α - (a.γ/8)*2 := by
    linarith only [a.width,a.order,a.relative]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop hp).eventually_ge_atTop (1+(117649*(J:ℝ)+343)+A)] with N hN he
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hN.le _)).trans_eq ?_
  rw [← Real.rpow_add hN,inv_pow,← Real.rpow_mul_natCast hN.le,← Real.rpow_neg hN.le]
  congr 1
  push_cast
  ring

theorem degree :
    ∃ p : ℕ, 20 ≤ p ∧ 1 ≤ (a.γ/8)*(p:ℝ) := by
  have hp : 0 < a.γ/8 := div_pos a.width (by norm_num)
  obtain ⟨p,hp'⟩ := exists_nat_ge (1/(a.γ/8))
  exact ⟨max 20 p,le_max_left ..,(div_le_iff₀' hp).mp
    (hp'.trans (Nat.cast_le.mpr (le_max_right ..)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trials
