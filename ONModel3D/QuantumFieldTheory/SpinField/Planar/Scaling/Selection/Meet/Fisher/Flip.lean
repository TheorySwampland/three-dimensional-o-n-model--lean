module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A centered test for a change of one letter. We keep the weights
unnormalized, so they may incorporate a hidden input and any fixed
terminal report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Finset
open scoped Classical

variable {X : Type} (w : X → ℝ) (e : Equiv.Perm X) (f g : X → ℝ)

def pair [Fintype X] (f g : X → ℝ) := ∑ x, w x * (f x * g x)

def change (f : X → ℝ) (x : X) := f x - f (e x)

def fraction (x : X) := w (e x) / (w x + w (e x))

def score (x : X) := fraction w e x * change e f x

theorem fraction_le (hw : ∀ x, 0 < w x) (x : X) : fraction w e x ≤ 1 :=
  (div_le_one (add_pos (hw _) (hw _))).mpr (le_add_of_nonneg_left (hw _).le)

theorem fraction_ge (hw : ∀ x, 0 < w x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, c * w x ≤ w (e x)) (x : X) :
    c / (1+c) ≤ fraction w e x := by
  unfold fraction
  rw [div_le_div_iff₀ (by positivity) (add_pos (hw _) (hw _))]
  linarith only [h x]

theorem change_score (he : Function.Involutive e) (hw : ∀ x, 0 < w x) :
    change e (score w e f) = change e f := by
  ext x
  unfold change score fraction change
  rw [he x,add_comm (w (e x)) (w x)]
  have hp := add_pos (hw x) (hw (e x))
  field_simp
  ring

variable [Fintype X]

theorem pairing (he : Function.Involutive e) :
    pair w (score w e f) (change e g) = 2 * pair w (score w e f) g := by
  have hs : (∑ x, w x * (score w e f x * g (e x))) = -pair w (score w e f) g := by
    rw [← Equiv.sum_comp e (fun x => w x * (score w e f x * g (e x))),pair,← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold score fraction change
    rw [he x,add_comm (w (e x)) (w x)]
    ring
  unfold pair change at *
  simp_rw [mul_sub,sum_sub_distrib]
  rw [hs]
  ring

theorem annihilate (he : Function.Involutive e) (hg : ∀ x, g (e x) = g x) :
    pair w (score w e f) g = 0 := by
  have h := pairing w e f g he
  simpa [pair,change,hg] using h.symm

def cost (g : X → ℝ) := ∑ x, w x * (change e g x)^2

theorem bound (he : Function.Involutive e) (hw : ∀ x, 0 < w x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, c * w x ≤ w (e x)) :
    c / (1+c) * cost w e g - cost w e (f-g) ≤
      4 * pair w (score w e f) g - 2 * pair w (score w e f) (score w e f) := by
  rw [show 4 * pair w (score w e f) g = 2 * (2 * pair w (score w e f) g) by ring,
    ← pairing w e f g he,← pairing w e f (score w e f) he,change_score w e f he hw]
  unfold cost pair
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hd : change e (f-g) x = change e f x - change e g x := by
    simp only [change,Pi.sub_apply]
    ring
  rw [hd,score]
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (fraction_ge w e hw hc h x) (sq_nonneg (change e g x))) (hw x).le
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (fraction_le w e hw x)
      (sq_nonneg (change e f x - change e g x))) (hw x).le
  linarith only [hl,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
