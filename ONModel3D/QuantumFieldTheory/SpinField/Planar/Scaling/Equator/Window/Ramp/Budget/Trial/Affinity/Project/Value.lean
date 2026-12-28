module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear cost after allowing a rotation at one end and conditioning on
a pair of signs. The two comparison factors combine before linearization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project

private theorem linear {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/256) :
    Real.exp (11*t) ≤ 1 + 22*t := by
  have h : 11*t < 1 := by linarith only [hu]
  have hs := mul_le_mul_of_nonneg_right hu ht
  refine (Real.exp_bound_div_one_sub_of_interval (by linarith only [ht]) h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  nlinarith only [hs,ht]

private theorem compare {t P Q U B : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/256) (hq : 0 ≤ Q)
    (h : P ≤ Real.exp (10*t) * Q) (g : Q ≤ Real.exp (10*t) * P)
    (he : |U - P| ≤ t * P)
    (hb : B ≤ Real.exp t * U) (ha : U ≤ Real.exp t * B) :
    |B - Q| ≤ 64 * t * Q := by
  have he₁ : U ≤ (1+t) * P := by linarith only [(abs_le.mp he).2]
  have he₂ : (1-t) * P ≤ U := by linarith only [(abs_le.mp he).1]
  have hl := linear ht hu
  have hs := mul_le_mul_of_nonneg_right hu ht
  have hz : 0 ≤ 1-t := by linarith only [hu]
  have hx : Real.exp (11*t) = Real.exp t * Real.exp (10*t) := by
    rw [← Real.exp_add,show (11:ℝ)*t = t + 10*t by ring]
  have hh : Real.exp (11*t) * (1+t) ≤ 1+64*t := by
    refine (mul_le_mul_of_nonneg_right hl (by linarith only [ht] : 0 ≤ 1+t)).trans ?_
    nlinarith only [hs,ht]
  have hk : Real.exp (11*t) * (1-64*t) ≤ 1-t := by
    refine (mul_le_mul_of_nonneg_right hl (by linarith only [hu] : 0 ≤ 1-64*t)).trans ?_
    nlinarith only [sq_nonneg t,ht]
  have hab : B ≤ (1+64*t) * Q := by
    refine hb.trans ((mul_le_mul_of_nonneg_left
      (he₁.trans (mul_le_mul_of_nonneg_left h (by linarith only [ht] : 0 ≤ 1+t)))
      (Real.exp_pos _).le).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hq)
    rw [hx]
    exact le_of_eq (by ring)
  have hba : (1-64*t) * Q ≤ B := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (11*t))
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hk hq).trans ((mul_le_mul_of_nonneg_left g hz).trans ?_)
    rw [mul_left_comm, hx, mul_comm (Real.exp t), mul_assoc]
    exact mul_le_mul_of_nonneg_left (he₂.trans ha) (Real.exp_pos _).le
  exact abs_le.mpr ⟨by linarith only [hba],by linarith only [hab]⟩

theorem value {δ P Q U V B Z : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1/16)
    (hz : 0 ≤ Z) (hq : 0 ≤ Q)
    (h : P * Z ≤ Real.exp (10*δ^2) * Q) (g : Q ≤ Real.exp (10*δ^2) * (P*Z))
    (he : |4*U - P| ≤ δ^2 * P) (hv : 4*V = Q)
    (hb : B ≤ Real.exp (δ^2) * U) (ha : U ≤ Real.exp (δ^2) * B) :
    |B * Z - V| ≤ 64 * δ^2 * V := by
  have ht : δ^2 ≤ 1/256 := (pow_le_pow_left₀ hδ hu 2).trans (by norm_num)
  have h₀ : |4*U*Z - P*Z| ≤ δ^2 * (P*Z) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hz
  have h₁ : 4*B*Z ≤ Real.exp (δ^2) * (4*U*Z) := by
    rw [← mul_assoc (Real.exp _), mul_left_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hz
  have h₂ : 4*U*Z ≤ Real.exp (δ^2) * (4*B*Z) := by
    rw [← mul_assoc (Real.exp _), mul_left_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hz
  have hd := compare (sq_nonneg δ) ht hq h g h₀ h₁ h₂
  rw [← hv, mul_assoc (4:ℝ), ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4),
    mul_left_comm (64*δ^2)] at hd
  exact le_of_mul_le_mul_left hd (by norm_num : (0:ℝ)<4)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project
end
