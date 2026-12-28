module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Moment

/-! Opposite charges at two distinct windows. Following each label
only to the opposite group avoids pairings internal to one window.
Repeated labels at the same site are permitted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open NonGaussian.Bridge Sector Collision.Group
open Collision.Replica.Weight (prod weighted)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {v w : I → ℝ} {B : ℝ}

private theorem labels (hw : 0 ≤ w) (k : ℕ) (F : (I → ℕ) → ℝ)
    (h : ∀ p, total p = k → (∀ i, p i ≠ 0 → w i ≠ 0) → F p ≤ B) :
    labelSum w k F ≤ (∑ i, w i)^k * B := by
  induction k generalizing F with
  | zero =>
    rw [labelSum_zero,pow_zero,one_mul]
    exact h 0 total_zero (by simp)
  | succ k ih =>
    rw [labelSum_succ,pow_succ',mul_assoc,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    refine mul_le_mul_of_nonneg_left (ih _ ?_) (hw i)
    intro p hp hs
    apply h
    · rw [total_add,total_single,hp]
    intro j hj
    by_cases he : j = i
    · exact he.symm ▸ hi
    exact hs j (by simpa only [Pi.add_apply,Pi.single_eq_of_ne he,add_zero] using hj)

theorem mixed (g : NonGaussian.Bridge.Graph I E) (hv : 0 ≤ v) (hw : 0 ≤ w) (k : ℕ) (hB : 0 ≤ B)
    (h : ∀ x y, v x ≠ 0 → w y ≠ 0 → response g 1 x y ≤ B) :
    labelSum v k (fun p => labelSum w k (residual g 1 p)) ≤
      (k.factorial:ℝ) * ((∑ i, v i) * (∑ i, w i) * B)^k := by
  refine le_trans ?_ (show (∑ i, v i)^k * ((∑ i, w i)^k * ((k.factorial:ℝ) * B^k)) =
    (k.factorial:ℝ) * ((∑ i, v i) * (∑ i, w i) * B)^k from by rw [mul_pow,mul_pow]; ring).le
  refine labels hv k _ fun p hp hs => labels hw k _ fun n _ ht => ?_
  have hh := weighted g (α := fun _ => B) (β := fun _ => 1)
    (fun _ => hB) (fun _ => zero_le_one) p n (fun x y hx hy => by
      rw [mul_one]
      exact h x y (hs x hx) (ht y hy))
  have he : prod (fun _ => B) p = B^k := by
    rw [prod,Finset.prod_pow_eq_pow_sum]
    exact congrArg (B ^ ·) hp
  simpa [hp,he,show prod (fun _ => (1:ℝ)) n = 1 by simp [prod]] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
