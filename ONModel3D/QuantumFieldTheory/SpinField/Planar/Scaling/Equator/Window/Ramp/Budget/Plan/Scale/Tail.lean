module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Pick the even moment before the final ratio threshold. Its
constant may depend arbitrarily on the chosen order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter

theorem even_order {α h : ℝ} (ha : 0 < α) (hh : 0 < h) (k : ℕ) :
    ∃ p : ℕ, Even p ∧ p ≠ 0 ∧ ∀ H : ℝ, ∀ᶠ N : ℝ in atTop,
      H ^ p * N ^ (-(epsilon α * h) / 4 * p) ≤ 1/N^k := by
  have hs := epsilon_pos ha
  have hx : 0 < epsilon α * h / 4 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_ge (((k:ℝ)+1)/(epsilon α*h/4))
  let p := 2*(n+1)
  have hp := hn.trans (Nat.cast_le.mpr (by unfold p; omega : n ≤ p))
  rw [div_le_iff₀ hx] at hp
  refine ⟨p,even_two_mul _,by unfold p; omega,fun H => ?_⟩
  filter_upwards [eventually_ge_atTop (H^p),eventually_ge_atTop 1] with N hH hN
  have hN' := zero_lt_one.trans_le hN
  refine (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hN'.le _)).trans ?_
  rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hN'.le,
    mul_comm N,← Real.rpow_add_one hN'.ne']
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hp])

theorem two_tails {N b c : ℝ} (hn : 2 ≤ N) (hb : b ≤ 1/N^49) (hc : c ≤ 1/N^49) :
    b+c ≤ 1/N^48 := by
  have hp := zero_lt_two.trans_le hn
  refine (add_le_add hb hc).trans ?_
  rw [← add_div,show (1:ℝ)+1 = 2 by norm_num]
  refine (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ N^49)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
