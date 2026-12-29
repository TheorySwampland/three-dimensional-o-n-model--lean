module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Forward relative entropy controls the difference of expectations
under two finite laws, by their squared Hellinger distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Distant

open Finset
open scoped Real

private theorem root_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) :
    (√a-√b)^2 ≤ a*Real.log (a/b) + (b-a) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hb, zero_mul, sub_zero, zero_add]
  let u := √a
  let v := √b
  have hu : 0 < u := Real.sqrt_pos.mpr h
  have hv : 0 < v := Real.sqrt_pos.mpr (hab h)
  have hU : u^2 = a := Real.sq_sqrt ha
  have hV : v^2 = b := Real.sq_sqrt hb
  have hl : Real.log (a/b) = 2*Real.log (u/v) := by
    rw [Real.log_div h.ne' (hab h).ne', Real.log_div hu.ne' hv.ne']
    dsimp only [u,v]
    rw [Real.log_sqrt ha, Real.log_sqrt hb]
    ring
  have he : a * (v/u) = u*v := by
    rw [← hU]
    field_simp
  have he' := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hu hv))
    (show 0 ≤ 2*a by positivity)
  rw [inv_div, mul_sub, mul_one, mul_assoc 2 a, he, ← mul_assoc] at he'
  have hlog : 2*a*Real.log (u/v) = a*Real.log (a/b) := by rw [hl]; ring
  rw [hlog] at he'
  change (u-v)^2 ≤ a * Real.log (a/b) + (b-a)
  nlinarith only [he',hU,hV]

variable {I : Type} [Fintype I] {p r : I → ℝ}

theorem l1_le_entropy (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hpm : (∑ i, p i) = 1) (hrm : (∑ i, r i) = 1)
    (hac : ∀ i, 0 < p i → 0 < r i) :
    (∑ i, |p i-r i|) ≤ 2*√(∑ i, p i * Real.log (p i/r i)) := by
  let d (i : I) := |√(p i)-√(r i)|
  let u (i : I) := √(p i)+√(r i)
  let K := ∑ i, p i * Real.log (p i/r i)
  have hd : (∑ i, d i ^2) ≤ K := by
    calc
      _ ≤ ∑ i, (p i * Real.log (p i/r i) + (r i-p i)) := by
        refine sum_le_sum fun i _ => ?_
        simpa only [d,sq_abs] using root_bound (hp i) (hr i) (hac i)
      _ = K := by rw [sum_add_distrib,sum_sub_distrib,hrm,hpm,sub_self,add_zero]
  have hu : (∑ i, u i ^2) ≤ 4 := by
    calc
      _ ≤ ∑ i, 2*(p i+r i) := by
        refine sum_le_sum fun i _ => ?_
        dsimp only [u]
        nlinarith only [Real.sq_sqrt (hp i), Real.sq_sqrt (hr i),
          sq_nonneg (√(p i)-√(r i))]
      _ = _ := by rw [← mul_sum,sum_add_distrib,hpm,hrm]; norm_num
  have hK : 0 ≤ K := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hd
  have he (i : I) : |p i-r i| = d i * u i := by
    have h : p i-r i = (√(p i)-√(r i))*(√(p i)+√(r i)) := by
      nlinarith only [Real.sq_sqrt (hp i),Real.sq_sqrt (hr i)]
    rw [h,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simp_rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  change (∑ i, d i * u i)^2 ≤ (2*√K)^2
  rw [mul_pow,Real.sq_sqrt hK,show (2:ℝ)^2 = 4 by norm_num,mul_comm (4:ℝ)]
  exact (sum_mul_sq_le_sq_mul_sq univ d u).trans
    (mul_le_mul hd hu (sum_nonneg fun _ _ => sq_nonneg _) hK)

theorem expectation_change (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hpm : (∑ i, p i) = 1) (hrm : (∑ i, r i) = 1)
    (hac : ∀ i, 0 < p i → 0 < r i)
    {C A : ℝ} (hC : (∑ i, p i * Real.log (p i/r i)) ≤ C)
    (hA : 0 ≤ A) (F : I → ℝ) (hF : ∀ i, |F i| ≤ A) :
    |(∑ i, p i * F i) - ∑ i, r i * F i| ≤ 2*A*√C := by
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |p i-r i| * A := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _)
    _ = (∑ i, |p i-r i|) * A := by rw [sum_mul]
    _ ≤ (2*√C)*A := mul_le_mul_of_nonneg_right ((l1_le_entropy hp hr hpm hrm hac).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC) (by norm_num))) hA
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Distant
