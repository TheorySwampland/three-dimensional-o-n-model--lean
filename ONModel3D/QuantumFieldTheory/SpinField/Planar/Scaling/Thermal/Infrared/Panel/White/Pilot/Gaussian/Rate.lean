module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The variance and clipping costs both decay fast enough to sum over
every surviving window in the ordinary thermal geometry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open Filter
open Equator.Window.Ramp.Budget.Plan.Scale
open scoped Real

theorem moment_order {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    ∃ k : ℕ, 1 ≤ k ∧ 16 ≤ sigma α h * k := by
  have hσ := sigma_pos hα hh
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (16 / sigma α h))
  have h₁ : (1:ℝ) ≤ (k:ℝ) := (le_max_left _ _).trans hk.le
  refine ⟨k, by exact_mod_cast h₁,?_⟩
  rw [mul_comm, ← div_le_iff₀ hσ]
  exact (le_max_right _ _).trans hk.le

theorem final_cost {α h : ℝ} {k : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hk : 16 ≤ sigma α h * k) (hσ : 0 < sigma α h) {p : ℕ} (hp : 20 ≤ p) :
    ∀ᶠ N : ℝ in atTop, ∀ M : ℝ, 0 ≤ M → M ≤ 343*N^3 →
      2*M * (omega α h N * √(C*N^3/N^p) + 3*C*(omega α h N)^(2*k)) ≤ N⁻¹ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (686*(√C+3*C))] with N hn hN
  intro M hM hM'
  have hn' : 0 < N := zero_lt_one.trans_le hn
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hθ : omega α h N ≤ 1 := by
    unfold omega
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show -sigma α h/4 ≤ (0:ℝ) by linarith)
  have hpow : (omega α h N)^(2*k) ≤ 1/N^8 := by
    unfold omega
    rw [← Real.rpow_mul_natCast hn'.le]
    refine le_trans (b := N^(-(8:ℝ))) (Real.rpow_le_rpow_of_exponent_le hn ?_) (le_of_eq ?_)
    · push_cast
      nlinarith only [hk]
    · rw [Real.rpow_neg hn'.le, Real.rpow_ofNat, one_div]
  have hg : √(C*N^3/N^p) ≤ √C / N^8 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow, Real.sq_sqrt hc, ← pow_mul]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < N^19)
      (pow_le_pow_right₀ hn (by omega : 19 ≤ p))).trans_eq ?_
    rw [show 19 = 3 + 8*2 by norm_num, pow_add]
    field_simp
  have hsmall : omega α h N * √(C*N^3/N^p) + 3*C*(omega α h N)^(2*k) ≤
      (√C+3*C)/N^8 := by
    refine (add_le_add ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hθ).trans hg)
      (mul_le_mul_of_nonneg_left hpow (by positivity))).trans_eq ?_
    rw [add_div]
    ring
  have he : 0 ≤ (√C+3*C)/N^8 := by positivity
  calc
    _ ≤ 2*M * ((√C+3*C)/N^8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ 2*(343*N^3) * ((√C+3*C)/N^8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by norm_num)) he
    _ = 686*(√C+3*C)/N^5 := by field_simp; ring
    _ ≤ N/N^5 := div_le_div_of_nonneg_right hN (by positivity)
    _ = 1/N^4 := by field_simp
    _ ≤ N⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one hn' ((pow_one N).symm.trans_le
        (pow_le_pow_right₀ hn (by norm_num : 1 ≤ 4)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
