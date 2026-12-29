module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Exponential power bounds on a dense set control a self-adjoint operator's norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} {R : ℝ}

private theorem even_moment_eq (hB : IsSelfAdjoint B) (x : E) (n : ℕ) :
    (⟪x, (B ^ (2*n)) x⟫_ℂ).re = ‖(B ^ n) x‖ ^ 2 := by
  have hstar : (B ^ n).adjoint = B ^ n := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (hB.pow n).star_eq
  have h := ContinuousLinearMap.adjoint_inner_right (B ^ n) x ((B ^ n) x)
  rw [hstar] at h
  rw [two_mul, pow_add, mul_apply_eq_comp, h]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem norm_apply_le_of_power_bound (hB : IsSelfAdjoint B) (hR : 0 ≤ R)
    {x : E} {C : ℝ} (hp : ∀ n : ℕ, ‖(B ^ n) x‖ ≤ C * R ^ n) : ‖B x‖ ≤ R * ‖x‖ := by
  by_contra! h
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun hx => by simp [hx] at h
  let q := ‖B x‖ / ‖x‖
  have hqR : R < q := (lt_div_iff₀ hx).mpr h
  have hq : 0 < q := hR.trans_lt hqR
  have hsq (n : ℕ) : ‖(B ^ n) x‖ ^ 2 ≤ ‖x‖ * ‖(B ^ (n+n)) x‖ := by
    rw [← even_moment_eq hB, two_mul]
    exact re_inner_le_norm (𝕜 := ℂ) x _
  have hl (k : ℕ) : ‖x‖ * q ^ (2 ^ k) ≤ ‖(B ^ (2 ^ k)) x‖ := by
    induction k with
    | zero =>
      rw [pow_zero, pow_one, pow_one]
      exact le_of_eq (by unfold q; field_simp)
    | succ k ih =>
      rw [pow_succ (2 : ℕ), mul_two, pow_add q]
      have hs := ((sq_le_sq₀ (mul_nonneg hx.le (pow_nonneg hq.le _)) (norm_nonneg _)).mpr ih).trans (hsq (2^k))
      apply le_of_mul_le_mul_left _ hx
      nlinarith only [hs]
  have ht : Tendsto (fun k : ℕ => C * (R/q) ^ (2 ^ k)) atTop (𝓝 0) := by
    have hq' := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR hq.le) ((div_lt_one hq).mpr hqR)
    simpa only [Function.comp_apply, mul_zero] using
      (hq'.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).const_mul C
  have hz : ‖x‖ ≤ 0 := ge_of_tendsto ht (.of_forall fun k => by
    change ‖x‖ ≤ C * (R/q) ^ (2 ^ k)
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hq _)]
    exact (hl k).trans (hp (2 ^ k)))
  exact hx.not_ge hz

theorem norm_le_of_power_bound (hB : IsSelfAdjoint B) {u : Set E} (hd : Dense u) (hR : 0 ≤ R)
    (hp : ∀ f ∈ u, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, ‖(B ^ n) f‖ ≤ C * R ^ n) : ‖B‖ ≤ R := by
  refine B.opNorm_le_bound hR fun x => ?_
  have hc : IsClosed {y : E | ‖B y‖ ≤ R * ‖y‖} := isClosed_le (B.continuous.norm) (continuous_norm.const_mul R)
  refine closure_minimal ?_ hc (hd x)
  intro y hy
  obtain ⟨C,_,hC⟩ := hp y hy
  exact norm_apply_le_of_power_bound hB hR hC

theorem norm_le_of_even_moment (hB : IsSelfAdjoint B) {u : Set E} (hd : Dense u) (hR : 0 ≤ R)
    (hp : ∀ f ∈ u, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, (⟪f, (B ^ (2*n)) f⟫_ℂ).re ≤ C * R ^ (2*n)) :
    ‖B‖ ≤ R := by
  refine norm_le_of_power_bound hB hd hR fun f hf => ?_
  obtain ⟨C,hC,hpow⟩ := hp f hf
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun n => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hR _))).mp
  rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm n 2, ← even_moment_eq hB]
  exact hpow n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
