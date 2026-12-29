module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Step
import Mathlib.Tactic.Positivity

/-! # Error after finitely many regularized transfer steps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem contract_pow {T : E →L[ℂ] E} (h : ‖T‖ ≤ 1) (m : ℕ) : ‖T ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | succ m ih =>
    rw [pow_succ]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans ih)

theorem regularize_error {T : E →L[ℂ] E} (ht : ‖T‖ ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ‖(((1 + ε)⁻¹ : ℝ) : ℂ) • (T + (ε : ℂ) • 1) - T‖ ≤ ε * 2 := by
  have hi : ‖(((1+ε)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right he.le)
  have hne : ((1+ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have heq : (((1 + ε)⁻¹ : ℝ) : ℂ) • (T + (ε : ℂ) • 1) - T =
      (((1 + ε)⁻¹ : ℝ) : ℂ) • ((ε : ℂ) • (1 - T)) := by
    calc
      _ = (((1 + ε)⁻¹ : ℝ) : ℂ) •
          (T + (ε : ℂ) • 1 - ((1+ε : ℝ) : ℂ) • T) := by
        rw [smul_sub,Complex.ofReal_inv,inv_smul_smul₀ hne]
      _ = _ := by
        rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,
          add_sub_add_left_eq_sub,smul_sub (ε : ℂ)]
  have ho : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  rw [heq,norm_smul,norm_smul,Complex.norm_real ε,Real.norm_eq_abs ε,abs_of_pos he]
  exact (mul_le_of_le_one_left (mul_nonneg he.le (norm_nonneg _)) hi).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add ho ht).trans_eq one_add_one_eq_two)) he.le)

theorem pow_error {S T : E →L[ℂ] E} (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1)
    {δ : ℝ} (h : ‖S-T‖ ≤ δ) (m : ℕ) :
    ‖S ^ m - T ^ m‖ ≤ m * δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T ^ m * S) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul]
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans ih)
    · rw [← mul_sub]
      exact (norm_mul_le ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (contract_pow ht _)).trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Energy
end
