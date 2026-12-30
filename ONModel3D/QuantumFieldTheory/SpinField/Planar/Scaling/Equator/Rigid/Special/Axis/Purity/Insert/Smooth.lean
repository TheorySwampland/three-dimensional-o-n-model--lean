module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! High powers of a positive contraction change slowly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E}

omit [CompleteSpace E] in
private theorem power_le (hn : ‖A‖ ≤ 1) (n : ℕ) (x : E) : ‖(A^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => rw [pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ((A.le_of_opNorm_le hn _).trans_eq (one_mul _)).trans ih

private theorem power_adjoint (hA : A.IsPositive) (n : ℕ) : adjoint (A^n) = A^n := by
  rw [← ContinuousLinearMap.star_eq_adjoint,star_pow,hA.isSelfAdjoint.star_eq]

/-- The quadratic form of a positive contraction decreases along powers. -/
private theorem form_step (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) (n : ℕ) (x : E) :
    0 ≤ (⟪x,(A^n) x⟫_ℂ).re ∧ (⟪x,(A^(n+1)) x⟫_ℂ).re ≤ (⟪x,(A^n) x⟫_ℂ).re := by
  have hhalf (k : ℕ) (T : E →L[ℂ] E) : ⟪x,(A^k * T * A^k) x⟫_ℂ = ⟪(A^k) x,T ((A^k) x)⟫_ℂ := by
    have h := ContinuousLinearMap.adjoint_inner_left (A^k) (T ((A^k) x)) x
    rw [power_adjoint hA] at h
    exact h.symm
  have hsq (y : E) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := by
    rw [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  have hone (y : E) : (⟪y,A y⟫_ℂ).re ≤ ‖y‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((A.le_of_opNorm_le hn _).trans_eq (one_mul _)) (norm_nonneg _)
  have hpos (y : E) : 0 ≤ (⟪y,A y⟫_ℂ).re := by
    have h := hA.inner_nonneg_right y
    exact (Complex.le_def.mp h).1
  have htwo (y : E) : ‖A y‖^2 ≤ (⟪y,A y⟫_ℂ).re := by
    -- the square of a positive contraction is below the contraction
    have h := (hA.re_inner_nonneg_right (y - A y))
    have h₁ : (⟪y,A y⟫_ℂ).re - ‖A y‖^2 = (⟪y - A y,A (y - A y)⟫_ℂ).re +
        ((⟪y,A (A y)⟫_ℂ).re - (⟪A y,A (A y)⟫_ℂ).re) := by
      have hs : ⟪A y,A y⟫_ℂ = ⟪y,A (A y)⟫_ℂ := by
        have h₂ := ContinuousLinearMap.adjoint_inner_left A (A y) y
        rwa [← ContinuousLinearMap.star_eq_adjoint,hA.isSelfAdjoint.star_eq] at h₂
      rw [← hsq,hs]
      simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,hs]
      ring
    have h₂ : (⟪A y,A (A y)⟫_ℂ).re ≤ (⟪y,A (A y)⟫_ℂ).re := by
      have hs : ⟪y,A (A y)⟫_ℂ = ⟪A y,A y⟫_ℂ := by
        have h₃ := ContinuousLinearMap.adjoint_inner_left A (A y) y
        rw [← ContinuousLinearMap.star_eq_adjoint,hA.isSelfAdjoint.star_eq] at h₃
        exact h₃.symm
      rw [hs,hsq]
      exact hone (A y)
    have h₃ : 0 ≤ (⟪y - A y,A (y - A y)⟫_ℂ).re := h
    linarith only [h₁,h₂,h₃]
  rcases Nat.even_or_odd' n with ⟨k,rfl | rfl⟩
  · have e₀ : A^(2*k) = A^k * 1 * A^k := by rw [mul_one,← pow_add,two_mul]
    have e₁ : A^(2*k+1) = A^k * A * A^k := by rw [← pow_succ,← pow_add]; congr 1; omega
    rw [e₀,e₁,hhalf,hhalf,one_apply_eq_self,hsq]
    exact ⟨sq_nonneg _,hone _⟩
  · have e₀ : A^(2*k+1) = A^k * A * A^k := by rw [← pow_succ,← pow_add]; congr 1; omega
    have e₁ : A^(2*k+1+1) = A^k * (A*A) * A^k := by
      rw [← mul_assoc,← pow_succ,← pow_succ,← pow_add]; congr 1; omega
    rw [e₀,e₁,hhalf,hhalf,mul_apply_eq_comp]
    refine ⟨hpos _,?_⟩
    have hs : ⟪(A^k) x,A (A ((A^k) x))⟫_ℂ = ⟪A ((A^k) x),A ((A^k) x)⟫_ℂ := by
      have h₃ := ContinuousLinearMap.adjoint_inner_left A (A ((A^k) x)) ((A^k) x)
      rw [← ContinuousLinearMap.star_eq_adjoint,hA.isSelfAdjoint.star_eq] at h₃
      exact h₃.symm
    rw [hs,hsq]
    exact htwo _

private theorem average {f : ℕ → ℝ} (h : ∀ k, f (k+1) ≤ f k) (m n : ℕ) :
    (n+1) * f (m+n) ≤ ∑ i ∈ Finset.range (n+1), f (m+i) := by
  have ha : Antitone f := antitone_nat_of_succ_le h
  have hs := Finset.card_nsmul_le_sum (Finset.range (n+1)) (fun i => f (m+i)) (f (m+n)) fun i hi =>
    ha (by have := Finset.mem_range.mp hi; omega)
  rw [Finset.card_range,nsmul_eq_mul] at hs
  exact_mod_cast hs

/-- One further power changes a high power by at most its inverse order. -/
theorem power_step (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) (m : ℕ) (x : E) :
    ‖(A^m) x - (A^(m+1)) x‖ ≤ ‖x‖ / (m+1) := by
  let z := x - A x
  let q (k : ℕ) : ℝ := (⟪x,(A^k) x⟫_ℂ).re
  let b (k : ℕ) : ℝ := (⟪z,(A^k) z⟫_ℂ).re
  let a (k : ℕ) : ℝ := q k - q (k+1)
  have hsq (y : E) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := by
    rw [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  have hb (k : ℕ) : 0 ≤ b k ∧ b (k+1) ≤ b k := form_step hA hn k z
  have hab (k : ℕ) : a k - a (k+1) = b k := by
    have h₁ (y : E) : ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := by
      have h := ContinuousLinearMap.adjoint_inner_left A y x
      rwa [← ContinuousLinearMap.star_eq_adjoint,hA.isSelfAdjoint.star_eq] at h
    have h₂ (y : E) : A ((A^k) y) = (A^(k+1)) y := by rw [pow_succ',mul_apply_eq_comp]
    have h₃ (y : E) : (A^k) (A y) = (A^(k+1)) y := by rw [pow_succ,mul_apply_eq_comp]
    have h₄ (y : E) : A ((A^(k+1)) y) = (A^(k+2)) y := by rw [pow_succ' A (k+1),mul_apply_eq_comp]
    simp only [a,b,q,z,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,h₁,h₂,h₃,h₄]
  have hq (k : ℕ) : 0 ≤ q k := (form_step hA hn k x).1
  have ha (k : ℕ) : 0 ≤ a k := sub_nonneg.mpr (form_step hA hn k x).2
  have ha' (k : ℕ) : a (k+1) ≤ a k := by linarith only [hab k,(hb k).1]
  have h₁ : (m+1) * a m ≤ ‖x‖^2 := by
    have h := average ha' 0 m
    simp only [zero_add] at h
    refine h.trans ?_
    rw [Finset.sum_range_sub' q (m+1)]
    have : q 0 = ‖x‖^2 := by simp only [q,pow_zero,one_apply_eq_self,hsq]
    linarith only [this,hq (m+1)]
  have h₂ : (m+1) * b (m+m) ≤ a m := by
    refine (average (fun k => (hb k).2) m m).trans ?_
    have hs : (∑ i ∈ Finset.range (m+1), b (m+i)) = a m - a (m+(m+1)) := by
      exact (Finset.sum_congr rfl fun i _ => (hab (m+i)).symm).trans
        (Finset.sum_range_sub' (fun i => a (m+i)) (m+1))
    rw [hs]
    linarith only [ha (m+(m+1))]
  have h₃ : ‖(A^m) x - (A^(m+1)) x‖^2 = b (m+m) := by
    have he : (A^m) x - (A^(m+1)) x = (A^m) z := by
      rw [map_sub,pow_succ,mul_apply_eq_comp]
    have h := ContinuousLinearMap.adjoint_inner_left (A^m) ((A^m) z) z
    rw [power_adjoint hA] at h
    rw [he,← hsq,h]
    simp only [b,pow_add,mul_apply_eq_comp]
  have hm : (0:ℝ) < m+1 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [h₃,div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = (m+1) * ((m+1) * b (m+m)) := by ring
    _ ≤ (m+1) * a m := mul_le_mul_of_nonneg_left h₂ hm.le
    _ ≤ _ := h₁

theorem power_change (hA : A.IsPositive) (hn : ‖A‖ ≤ 1) (m n : ℕ) :
    ‖A^m - A^(m+n)‖ ≤ n / (m+1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [sub_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := power_step hA hn (m+n) x
    have hm : (0:ℝ) < m+1 := by positivity
    have h' : ‖x‖ / ((m+n:ℕ)+1) ≤ ‖x‖ / (m+1) := by
      push_cast
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((A^(m+n)) x) _).trans
      ((add_le_add ih (h.trans h')).trans_eq ?_)
    push_cast
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
