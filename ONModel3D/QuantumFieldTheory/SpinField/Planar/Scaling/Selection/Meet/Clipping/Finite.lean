module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Ratio
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clip a likelihood increment between one half and two. The
second moment in the symmetric mixture controls every signed test,
and any prescribed higher moment controls the discarded mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping

open Asymptotics Real Filter Finset
open scoped Topology

variable {p q A B : ℝ}

/-- The signed likelihood contribution on the common good set. -/
def clip (p q : ℝ) := if q ≤ 2*p ∧ p ≤ 2*q then p-q else 0

theorem clip_le (hp : 0 ≤ p) (hq : 0 ≤ q) : |clip p q| ≤ q := by
  unfold clip
  split
  · next h => exact abs_le.mpr ⟨by linarith only [hp],by linarith only [h.2]⟩
  rwa [abs_zero]

theorem clip_contrast (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |clip p q| ≤ 3 * q * |contrast p q| := by
  by_cases hz : p+q = 0
  · have hq₀ : q = 0 := by linarith only [hp,hq,hz]
    rw [hq₀,mul_zero,zero_mul]
    exact clip_le hp le_rfl
  have ht := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hz)
  unfold clip
  split
  · next h =>
    have he : |p-q| = (p+q) * |contrast p q| := by
      rw [contrast, abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.2]) (abs_nonneg _)
  rw [abs_zero]
  positivity

theorem discarded (hp : 0 ≤ p) (hq : 0 ≤ q) (k : ℕ) :
    |clip p q - (p-q)| ≤ 2 * 3^k * ((p+q)/2 * |contrast p q|^k) := by
  unfold clip
  split
  · rw [sub_self,abs_zero]
    positivity
  next h =>
    have he : p+q < 3 * |p-q| := by
      by_contra! hn
      exact h ⟨by linarith only [hn,neg_le_abs (p-q)],by linarith only [hn,le_abs_self (p-q)]⟩
    have ht : 0 < p+q := by
      have hh : |p-q| ≤ p+q := abs_le.mpr ⟨by linarith only [hp],by linarith only [hq]⟩
      linarith only [hh,he]
    have hv : 1 ≤ 3 * |contrast p q| := by
      rw [contrast,abs_div,abs_of_pos ht,← mul_div_assoc,one_le_div ht]
      exact he.le
    rw [zero_sub,abs_neg]
    have hh : |p-q| ≤ p+q := abs_le.mpr ⟨by linarith only [hp],by linarith only [hq]⟩
    refine hh.trans ((le_mul_of_one_le_right ht.le (one_le_pow₀ hv (n := k))).trans_eq ?_)
    rw [mul_pow]
    ring

variable (P : Pair)

def square (f : P.Ω → ℝ) := √(∑ x ∈ P.atoms, P.q x * f x ^ 2)

def value (f : P.Ω → ℝ) := ∑ x ∈ P.atoms, clip (P.p x) (P.q x) * f x

def direct (f : P.Ω → ℝ) := ∑ x ∈ P.atoms, (P.p x - P.q x) * f x

theorem weighted (g f : P.Ω → ℝ) :
    ∑ x ∈ P.atoms, P.q x * |g x| * |f x| ≤ square P g * square P f := by
  let v (h : P.Ω → ℝ) := fun x => √(P.q x) * |h x|
  have hs (h : P.Ω → ℝ) : ∑ x ∈ P.atoms, v h x ^ 2 =
      ∑ x ∈ P.atoms, P.q x * h x ^ 2 := by
    refine sum_congr rfl fun x hx => ?_
    unfold v
    rw [mul_pow,Real.sq_sqrt (P.right x hx),sq_abs]
  have he := Real.sum_mul_le_sqrt_mul_sqrt P.atoms (v g) (v f)
  rw [hs,hs] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun x hx => ?_
  unfold v
  rw [mul_mul_mul_comm (√(P.q x)),← sq,Real.sq_sqrt (P.right x hx),mul_assoc]

theorem bounded (h : ∑ x ∈ P.atoms, P.q x = 1) (f : P.Ω → ℝ) :
    |value P f| ≤ square P f := by
  rw [value]
  have he := weighted P (fun _ => 1) f
  simp only [abs_one,mul_one,square,one_pow,h,Real.sqrt_one,one_mul] at he
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans he)
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (clip_le (P.left x hx) (P.right x hx)) (abs_nonneg _)

theorem bound (hA : 0 ≤ A) (hm : P.moment 2 ≤ A ^ 2) (f : P.Ω → ℝ) :
    |value P f| ≤ 6 * A * square P f := by
  rw [value]
  let g := fun x => contrast (P.p x) (P.q x)
  have hg : square P g ≤ 2*A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,le_trans ?_ (show 2 * P.moment 2 ≤ (2*A)^2 by nlinarith only [hm])⟩
    rw [Pair.moment,mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [← mul_assoc,show 2 * ((P.p x + P.q x)/2) = P.p x + P.q x from by ring,sq_abs]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (P.left x hx)) (sq_nonneg _)
  have hf : 0 ≤ square P f := Real.sqrt_nonneg _
  have ht := (weighted P g f).trans (mul_le_mul_of_nonneg_right hg hf)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [abs_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (clip_contrast (P.left x hx) (P.right x hx)) (abs_nonneg _)

theorem bias (f : P.Ω → ℝ) (hf : ∀ x ∈ P.atoms, |f x| ≤ B) (k : ℕ) :
    |value P f - direct P f| ≤ 2 * 3^k * B * P.moment k := by
  rw [value,direct,← sum_sub_distrib,Pair.moment,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul (discarded (P.left x hx) (P.right x hx) k) (hf x hx) (abs_nonneg _)
    (by have hp := P.left x hx; have hq := P.right x hx; positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping
