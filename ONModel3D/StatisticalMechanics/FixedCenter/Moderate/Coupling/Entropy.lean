module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The entropy of finite positive weights which are not normalized, used to pay for
the sites which an ordered coupling moves by a large factor,
critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The mass of `f` times its relative entropy with respect to `m`. -/
def entropy (f m : A → ℝ) : ℝ :=
  ∑ x, f x * Real.log (f x / m x) - (∑ x, f x) * Real.log ((∑ x, f x) / ∑ x, m x)

theorem tangent {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    x * Real.log c + x - c * y ≤ x * Real.log (x / y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc hy) hx)
  have he : Real.log (c * y / x) = Real.log c - Real.log (x / y) := by
    rw [Real.log_div (mul_pos hc hy).ne' hx.ne', Real.log_mul hc.ne' hy.ne',
      Real.log_div hx.ne' hy.ne']
    ring
  rw [he] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (c * y / x - 1) = c * y - x := by field_simp
  rw [h3] at h2
  linarith

/-- A lower bound which reads one set. -/
theorem entropy_set [DecidableEq A] {p m : A → ℝ} (hp : ∀ x, 0 < p x) (hm : ∀ x, 0 < m x)
    (h1 : ∑ x, p x = 1) (S : Finset A) {c : ℝ} (hc : 0 < c) :
    (∑ x ∈ S, p x) * Real.log c + (1 - c) * ((∑ x ∈ S, m x) / ∑ x, m x) ≤ entropy p m := by
  have hn : (univ : Finset A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h1
    exact zero_ne_one h1
  have hT : 0 < ∑ x, m x := sum_pos (fun x _ => hm x) hn
  set T := ∑ x, m x with hTd
  have he : entropy p m = ∑ x, p x * Real.log (p x / (m x / T)) := by
    rw [entropy, h1, one_mul, one_div, Real.log_inv, sub_neg_eq_add]
    have (x : A) : p x * Real.log (p x / (m x / T)) =
        p x * Real.log (p x / m x) + p x * Real.log T := by
      rw [div_div_eq_mul_div, mul_div_right_comm, Real.log_mul (div_pos (hp x) (hm x)).ne' hT.ne']
      ring
    simp only [this, sum_add_distrib, ← sum_mul, h1, one_mul, ← hTd]
  have hs := sum_le_sum fun x (_ : x ∈ S) => tangent (hp x) (div_pos (hm x) hT) hc
  have hs' := sum_le_sum fun x (_ : x ∈ Sᶜ) => tangent (hp x) (div_pos (hm x) hT) one_pos
  have hq : (∑ x ∈ S, m x) / T + (∑ x ∈ Sᶜ, m x) / T = 1 := by
    rw [← add_div, sum_add_sum_compl, ← hTd, div_self hT.ne']
  have hr : (∑ x ∈ S, p x) + ∑ x ∈ Sᶜ, p x = 1 := by rw [sum_add_sum_compl, h1]
  rw [he, ← sum_add_sum_compl S]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← Finset.sum_div, Real.log_one,
    mul_zero, zero_add, one_mul] at hs hs'
  linarith

theorem entropy_nonneg_one [DecidableEq A] {p m : A → ℝ} (hp : ∀ x, 0 < p x) (hm : ∀ x, 0 < m x)
    (h1 : ∑ x, p x = 1) : 0 ≤ entropy p m := by
  simpa using entropy_set hp hm h1 ∅ one_pos

/-- The entropy is homogeneous in both weights. -/
theorem entropy_scale (f m : A → ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hf : ∀ x, 0 < f x)
    (hm : ∀ x, 0 < m x) :
    entropy (fun x => c * f x) (fun x => d * m x) = c * entropy f m := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [entropy]
  have hF : 0 < ∑ x, f x := sum_pos (fun x _ => hf x) univ_nonempty
  have hM : 0 < ∑ x, m x := sum_pos (fun x _ => hm x) univ_nonempty
  have hl {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Real.log (c * a / (d * b)) = Real.log (a / b) + Real.log (c / d) := by
    rw [mul_div_mul_comm, Real.log_mul (div_pos hc hd).ne' (div_pos ha hb).ne', add_comm]
  simp only [entropy, ← mul_sum, hl hF hM, hl (hf _) (hm _), mul_assoc, mul_add, sum_add_distrib,
    ← sum_mul, mul_sub]
  ring

/-- The entropy of a joint weight is the sum over its first part and its fibres. -/
theorem entropy_prod (f m : A × B → ℝ) :
    entropy f m = entropy (fun x => ∑ y, f (x,y)) (fun x => ∑ y, m (x,y)) +
      ∑ x, entropy (fun y => f (x,y)) fun y => m (x,y) := by
  simp only [entropy, Fintype.sum_prod_type, sum_sub_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
