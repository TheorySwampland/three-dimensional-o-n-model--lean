module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An eventual bound on the powers of a normal operator gives the
one-step bound on the same vector. Dyadic iteration removes the
vector-dependent constant in the power bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Filter ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} {R : ℝ}

theorem normal_square (hB : IsStarNormal B) (x : E) : ‖B x‖^2 ≤ ‖x‖ * ‖(B^2) x‖ := by
  rw [B.apply_norm_sq_eq_inner_adjoint_right]
  have h := re_inner_le_norm (𝕜 := ℂ) x ((B.adjoint ∘L B) x)
  rw [ContinuousLinearMap.comp_apply, ← isStarNormal_iff_norm_eq_adjoint.mp hB] at h
  simpa only [pow_two, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h

theorem normal_vector_bound (hB : IsStarNormal B) (hR : 0 < R) (x : E)
    (h : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ‖(B^m) x‖^2 ≤ C * R^(2*m)) :
    ‖B x‖ ≤ R * ‖x‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let _ : IsStarNormal B := hB
  let u (m : ℕ) := ‖(B^m) x‖ / (R^m * ‖x‖)
  have hu (m : ℕ) : 0 ≤ u m := div_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hR.le _) hx.le)
  have hstep (m : ℕ) : u m ^ 2 ≤ u (m*2) := by
    have hs : ‖(B^m) x‖^2 ≤ ‖x‖ * ‖(B^(m*2)) x‖ := by
      rw [pow_mul]
      exact normal_square (inferInstance : IsStarNormal (B^m)) x
    dsimp only [u]
    rw [div_pow]
    refine (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
    rw [pow_mul R, mul_pow]
    field_simp [hR.ne', hx.ne']
  have hdyad (k : ℕ) : u 1 ^ (2^k) ≤ u (2^k) := by
    induction k with
    | zero => simp only [pow_zero, pow_one, le_rfl]
    | succ k ih =>
      rw [pow_succ (2:ℕ), pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (hu 1) _) ih 2).trans (hstep _)
  obtain ⟨C, hC⟩ := h
  have hbounded : ∀ᶠ m : ℕ in atTop, u m ≤ Real.sqrt (C / ‖x‖^2) := by
    filter_upwards [hC] with m hm
    apply Real.le_sqrt_of_sq_le
    dsimp only [u]
    rw [div_pow]
    refine (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
    rw [mul_comm 2 m, pow_mul R, mul_pow]
    field_simp [hR.ne']
  by_contra! hbad
  have h₁ : 1 < u 1 := (lt_div_iff₀ (mul_pos (pow_pos hR 1) hx)).mpr (by simpa using hbad)
  have hm : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have ht := (tendsto_pow_atTop_atTop_of_one_lt h₁).comp hm
  obtain ⟨k, hk, hk'⟩ := ((ht.eventually_gt_atTop (Real.sqrt (C / ‖x‖^2))).and (hm.eventually hbounded)).exists
  exact (not_le_of_gt hk) ((hdyad k).trans hk')

theorem normal_norm_bound (hB : IsStarNormal B) (hR : 0 < R) {D : Set E} (hD : Dense D)
    (h : ∀ x ∈ D, ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ‖(B^m) x‖^2 ≤ C * R^(2*m)) :
    ‖B‖ ≤ R := by
  apply B.opNorm_le_bound hR.le
  intro x
  have hc : IsClosed {y : E | ‖B y‖ ≤ R * ‖y‖} :=
    isClosed_le B.continuous.norm (continuous_const.mul continuous_norm)
  exact closure_minimal (fun y hy => normal_vector_bound hB hR y (h y hy)) hc (hD x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
