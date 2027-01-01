module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Reserve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After the period and both widths are fixed, choose a small
positive exponent inside the gap above energy three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Network
open Real (log exp)

theorem surplus {B δ ε : ℝ} (hb : 4096 ≤ B) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ d v : ℝ, 3 < d ∧ d < 3 + 10*δ ∧ 1 ≤ v ∧ log v ≤ ε ∧
      v * B^3 = B^d ∧ 36 * B^d ≤ B^(44:ℝ) ∧ v * (B⁻¹)^20 ≤ Flow.markPrice B := by
  have h : 1 < B := lt_of_lt_of_le (by norm_num) hb
  have h₀ := zero_lt_one.trans h
  have hl := Real.log_pos h
  let a := min 1 (min δ (ε / log B))
  have ha : 0 < a := lt_min one_pos (lt_min hδ (div_pos hε hl))
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₂ : a ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a * log B ≤ ε := (le_div_iff₀ hl).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a + 3,B^a,by linarith only [ha],by linarith only [ha₂,hδ],
    Real.one_le_rpow h.le ha.le,?_,?_,?_,?_⟩
  · rwa [Real.log_rpow h₀]
  · rw [Real.rpow_add h₀,Real.rpow_ofNat]
  · calc
      _ ≤ B * B^(a+3) := mul_le_mul_of_nonneg_right (by linarith only [hb])
        (Real.rpow_pos_of_pos h₀ _).le
      _ = B^((a+3)+1) := by rw [Real.rpow_add_one h₀.ne',mul_comm]
      _ ≤ B^(44:ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith only [ha₁])
  have h₁ : B^a ≤ B := (Real.rpow_le_rpow_of_exponent_le h.le ha₁).trans_eq (Real.rpow_one _)
  have h₂ : exp 5 ≤ B := by
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 5
    have hev : exp 5 = exp 1 ^ 5 := by
      simp
    rw [hev]
    exact he.trans (by norm_num; linarith only [hb])
  have h₃ : B⁻¹ ≤ exp (-5) := by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h₂
  calc
    _ ≤ B * (B⁻¹)^5 := mul_le_mul h₁
      (pow_le_pow_of_le_one (inv_pos.mpr h₀).le (inv_le_one_of_one_le₀ h.le)
        (by decide : 5 ≤ (20:ℕ))) (by positivity) h₀.le
    _ = (B⁻¹)^3 * B⁻¹ := by
      rw [pow_succ _ 4,mul_comm ((B⁻¹)^4),← mul_assoc,mul_inv_cancel₀ h₀.ne',one_mul,pow_succ _ 3]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
