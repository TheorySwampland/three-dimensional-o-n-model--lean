module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Weighted
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A balanced group uses one marked crossing and forces another. Every unbalanced group of even length already requires two crossings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Collision
open Collision.Removal (mark mark_cons)
open Collision.Group.Word (loss)

variable {F : Stable.Data Bool} {A D : ℝ} {x y : Bool} {a b c d n m : ℕ}

/-- A single charge word, with all its labels equal. -/
def single (F : Stable.Data Bool) (x : Bool) (a b : ℕ) :=
  (F (List.replicate a x) (List.replicate b x)).re

/-- A common majorant for all charge choices at two fixed even degrees. -/
def cost (A : ℝ) (n m : ℕ) := (1 + n * (m : ℝ)) * ((n+m).factorial : ℝ) * A^(n+m)

private theorem repeated (f : Bool → List Bool → ℝ) (x : Bool) (n : ℕ) :
    mark f (List.replicate (n+1) x) = ((n+1:ℕ) : ℝ) * f x (List.replicate n x) := by
  induction n generalizing f with
  | zero => simp [mark]
  | succ n ih =>
    rw [List.replicate_succ,mark_cons,ih]
    simp only [List.replicate_succ,Nat.cast_add,Nat.cast_one]
    ring

variable (h : Bounds F A D)
include h

theorem Bounds.swap :
    word F x y a b c d = word F y x c d a b :=
  congrArg Complex.re (h.stable.symmetric.perm List.perm_append_comm List.perm_append_comm)

private theorem Bounds.balanced (hne : x ≠ y) (n m : ℕ) :
    word F x y n n m m ≤ single F x n n * single F y m m + cost A n m * D^2 := by
  have hA := h.unit
  have hp := zero_lt_one.trans_le hA
  have hD := h.nonneg
  refine (h.group (List.replicate n x) (List.replicate n x)
    (List.replicate m y) (List.replicate m y) rfl).upper.trans (add_le_add le_rfl ?_)
  cases n with
  | zero =>
    simp only [loss,mark,List.replicate_zero,List.length_nil,Finset.univ_eq_empty,Finset.sum_empty]
    unfold cost
    positivity
  | succ n =>
    cases m with
    | zero =>
      simp only [loss,mark,List.replicate_zero,List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,
        Finset.sum_const_zero]
      unfold cost
      positivity
    | succ m =>
      let N := n+1+(m+1)
      have hw : word F x y n (n+1) (m+1) m ≤ (N.factorial : ℝ) * A^N * D := by
        rw [h.swap]
        have hu := h.weighted (x := y) (y := x) (a := m+1) (b := m) (c := n)
          (d := n+1) (k := 1) hne.symm le_rfl
        rw [pow_one] at hu
        have hm : m+1+n ≤ N := by unfold N; omega
        refine hu.trans (mul_le_mul_of_nonneg_right ?_ hD)
        exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hm))
          (pow_le_pow_right₀ hA hm) (by positivity) (by positivity)
      rw [loss,repeated,repeated,h.cross x y hne]
      change ((n+1:ℕ):ℝ) * (((m+1:ℕ):ℝ) * (D * word F x y n (n+1) (m+1) m)) ≤ _
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw hD) (by positivity)) (by positivity)).trans ?_
      unfold cost N
      push_cast
      exact le_of_sub_nonneg (by ring_nf; positivity)

theorem Bounds.difference (hne : x ≠ y) (ha : a+b = 2*n) (hc : c+d = 2*m) :
    word F x y a b c d ≤ single F x a b * single F y c d + cost A n m * D^2 := by
  have hA := zero_lt_one.trans_le h.unit
  have h₀ : 0 ≤ single F x a b * single F y c d :=
    mul_nonneg (h.stable.nonneg _ _) (h.stable.nonneg _ _)
  by_cases hsum : a+c = b+d
  · by_cases he : a = b
    · have hx : a = n := by omega
      have hy : c = m := by omega
      have hb : b = n := by omega
      have hd : d = m := by omega
      rw [hx,hy,hb,hd]
      exact h.balanced hne n m
    refine le_add_of_nonneg_of_le h₀ ?_
    have hu : word F x y a b c d ≤ ((n+m).factorial : ℝ) * A^(n+m) * D^2 := by
      rcases lt_or_gt_of_ne he with hl|hl
      · rw [h.swap]
        have h' := h.weighted (c := a) (d := b) hne.symm (by omega : d+2 ≤ c)
        rwa [show c+a = n+m by omega] at h'
      have h' := h.weighted (c := c) (d := d) hne (by omega : b+2 ≤ a)
      rwa [show a+c = n+m by omega] at h'
    unfold cost
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  unfold word
  rw [h.stable.symmetric.neutral _ _ (by simpa only [List.length_append,List.length_replicate]
    using hsum),Complex.zero_re]
  exact add_nonneg h₀ (by unfold cost; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
