module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Flip
public import Mathlib.Logic.Equiv.Basic

/-! Two independent letter changes leave the local normalizing
fraction invariant. Independence of a product weight is checked
one factor at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Finset
open scoped Classical

variable {I A : Type} (a b : A)

def toggle (i : I) : Equiv.Perm (I → A) where
  toFun x k := if k = i then Equiv.swap a b (x k) else x k
  invFun x k := if k = i then Equiv.swap a b (x k) else x k
  left_inv x := by
    ext k
    by_cases h : k = i <;> simp [h]
  right_inv x := by
    ext k
    by_cases h : k = i <;> simp [h]

theorem twice (i : I) : Function.Involutive (toggle a b i) :=
  (toggle a b i).left_inv

theorem at_site (i : I) (x : I → A) : toggle a b i x i = Equiv.swap a b (x i) :=
  ite_eq_left rfl

theorem away {i j : I} (h : j ≠ i) (x : I → A) : toggle a b i x j = x j :=
  ite_eq_right h

theorem commute (i j : I) (x : I → A) :
    toggle a b j (toggle a b i x) = toggle a b i (toggle a b j x) := by
  ext k
  by_cases h : i = j
  · subst j
    rfl
  by_cases hi : k = i
  · subst k
    rw [away a b h,at_site,at_site,away a b h]
  by_cases hj : k = j
  · subst k
    rw [away a b (Ne.symm h),at_site,at_site,away a b (Ne.symm h)]
  rw [away a b hj,away a b hi,away a b hi,away a b hj]

variable {X : Type} (e d : Equiv.Perm X)

def Separate (u : X → ℝ) := ∀ x, u (d (e x)) * u x = u (d x) * u (e x)

theorem Separate.of_constant {u : X → ℝ} (hc : ∀ x, d (e x) = e (d x))
    (h : (∀ x, u (e x) = u x) ∨ (∀ x, u (d x) = u x)) : Separate e d u := by
  intro x
  rcases h with h|h
  · rw [hc,h,h]
  rw [h,h,mul_comm]

variable {e d}

theorem Separate.mul {u v : X → ℝ} (hu : Separate e d u) (hv : Separate e d v) :
    Separate e d (fun x => u x * v x) := by
  intro x
  dsimp only
  rw [mul_mul_mul_comm,hu,hv,mul_mul_mul_comm]

theorem Separate.prod {J : Type} [Fintype J] {u : J → X → ℝ}
    (hu : ∀ j, Separate e d (u j)) :
    Separate e d (fun x => ∏ j, u j x) := by
  intro x
  dsimp only
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => hu j x

theorem Separate.invariant {u : X → ℝ} (h : Separate e d u) (hu : ∀ x, 0 < u x)
    (x : X) : fraction u d (e x) = fraction u d x := by
  unfold fraction
  rw [div_eq_div_iff (add_pos (hu _) (hu _)).ne' (add_pos (hu _) (hu _)).ne',
    mul_add,mul_add,h,mul_comm (u (d (e x))) (u (d x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
