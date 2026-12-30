module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The norm of an operator is determined by the growth of the powers of its
square on a total family of vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

private theorem root_le {c M K : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, c ^ 2^n ≤ K * M ^ 2^n) : c ≤ M := by
  by_contra! hlt
  rcases hM.eq_or_lt with hz | hz
  · have h₀ := h 0
    rw [← hz] at h₀ hlt
    simp only [pow_zero,pow_one,mul_zero] at h₀
    linarith only [h₀,hlt]
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K ((one_lt_div hz).mpr hlt)
    have hp := h n
    rw [← div_le_iff₀ (by positivity),← div_pow] at hp
    have hq := pow_le_pow_right₀ ((one_lt_div hz).mpr hlt).le (Nat.lt_two_pow_self (n := n)).le
    linarith only [hn,hp,hq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem square_step {T : E →L[ℂ] E} (hT : adjoint T = T) (x : E) (j : ℕ) :
    ‖(T^j) x‖ ^ 2 ≤ ‖x‖ * ‖(T^(2*j)) x‖ := by
  have hj : adjoint (T^j) = T^j := by
    rw [← ContinuousLinearMap.star_eq_adjoint,star_pow,ContinuousLinearMap.star_eq_adjoint,hT]
  have h : ⟪(T^j) x,(T^j) x⟫_ℂ = ⟪x,(T^(2*j)) x⟫_ℂ := by
    have hi := ContinuousLinearMap.adjoint_inner_left (T^j) ((T^j) x) x
    rw [hj] at hi
    rw [two_mul,pow_add,mul_apply_eq_comp]
    exact hi
  have hn := congrArg norm h
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hn
  rw [hn]
  exact norm_inner_le_norm _ _

private theorem dyadic {T : E →L[ℂ] E} (hT : adjoint T = T) {x : E} (hx : x ≠ 0) (n : ℕ) :
    (‖T x‖ / ‖x‖) ^ 2^n ≤ ‖(T^(2^n)) x‖ / ‖x‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h := square_step hT x (2^n)
    calc
      _ = ((‖T x‖ / ‖x‖) ^ 2^n) ^ 2 := by rw [pow_succ 2 n,pow_mul]
      _ ≤ (‖(T^(2^n)) x‖ / ‖x‖) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ _ := by
        rw [div_pow,div_le_div_iff₀ (by positivity) hx',pow_succ' 2 n]
        calc
          _ ≤ (‖x‖ * ‖(T^(2*2^n)) x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h hx'.le
          _ = _ := by ring

/-- Bound the square of the operator by its powers on a total family. -/
theorem norm_of_powers (S : E →L[ℂ] E) {G : Set E}
    (hG : (Submodule.span ℂ G).topologicalClosure = ⊤) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ G, ∃ K : ℝ, ∀ k : ℕ, ‖⟪x,((adjoint S * S)^k) x⟫_ℂ‖ ≤ K^2 * M^k) :
    ‖S‖ ^ 2 ≤ M := by
  let T := adjoint S * S
  have hT : adjoint T = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp only [T,← ContinuousLinearMap.star_eq_adjoint,star_mul,star_star]
  have hT' (k : ℕ) : adjoint (T^k) = T^k := by
    rw [← ContinuousLinearMap.star_eq_adjoint,star_pow,ContinuousLinearMap.star_eq_adjoint,hT]
  let D : Submodule ℂ E :=
    { carrier := {x | ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, ‖(T^k) x‖ ≤ K * M^k}
      zero_mem' := ⟨0,le_rfl,fun k => by rw [map_zero,norm_zero,zero_mul]⟩
      add_mem' := by
        rintro x y ⟨K,hK,hx⟩ ⟨L,hL,hy⟩
        exact ⟨K+L,add_nonneg hK hL,fun k => by
          rw [map_add,add_mul]
          exact (norm_add_le _ _).trans (add_le_add (hx k) (hy k))⟩
      smul_mem' := by
        rintro c x ⟨K,hK,hx⟩
        exact ⟨‖c‖*K,by positivity,fun k => by
          rw [map_smul,norm_smul,mul_assoc]
          exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)⟩ }
  have hle : Submodule.span ℂ G ≤ D := Submodule.span_le.mpr fun x hx => by
    obtain ⟨K,hK⟩ := h x hx
    refine ⟨|K|,abs_nonneg K,fun k => ?_⟩
    have hk := hK (2*k)
    have he : ⟪x,(T^(2*k)) x⟫_ℂ = ⟪(T^k) x,(T^k) x⟫_ℂ := by
      have hi := ContinuousLinearMap.adjoint_inner_left (T^k) ((T^k) x) x
      rw [hT'] at hi
      rw [two_mul,pow_add,mul_apply_eq_comp]
      exact hi.symm
    change ‖⟪x,(T^(2*k)) x⟫_ℂ‖ ≤ _ at hk
    rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_mul',← mul_pow,
      ← sq_abs (K * M^k),abs_mul,abs_of_nonneg (pow_nonneg hM k)] at hk
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hk
  have hb (x : E) (hx : x ∈ D) : ‖T x‖ ≤ M * ‖x‖ := by
    obtain ⟨K,hK,hk⟩ := hx
    by_cases hz : x = 0
    · rw [hz,map_zero,norm_zero,mul_zero]
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hz
    refine (div_le_iff₀ hx').mp (root_le (K := K / ‖x‖) hM fun n => ?_)
    refine (dyadic hT hz n).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hk _) hx'.le
  have hall (x : E) : ‖T x‖ ≤ M * ‖x‖ := by
    have hx : x ∈ (Submodule.span ℂ G).topologicalClosure := hG ▸ Submodule.mem_top
    exact closure_minimal (t := {y | ‖T y‖ ≤ M * ‖y‖}) (fun y hy => hb y (hle hy))
      (isClosed_le T.continuous.norm (continuous_norm.const_mul M)) hx
  have hs (x : E) : ‖S x‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
    have he : ⟪S x,S x⟫_ℂ = ⟪x,T x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right S x (S x)).symm
    have hn := congrArg norm he
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hn
    rw [hn]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hall x) (norm_nonneg x)).trans_eq ?_)
    ring
  have hr : ‖S‖ ≤ √M := S.opNorm_le_bound (Real.sqrt_nonneg _) fun x => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt hM]
    exact hs x
  exact (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq (Real.sq_sqrt hM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
