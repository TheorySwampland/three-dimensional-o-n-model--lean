module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Definition
public import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Exponential of a locally nilpotent generator

The finite sum is evaluated at the first convenient truncation on each
vector. A common truncation proves linearity on the full algebraic space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Shift

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {T X Y Z : Module.End ℝ W} {x : W} {m n : ℕ}

def Nil (T : Module.End ℝ W) : Prop := ∀ x, ∃ n : ℕ, (T^n) x = 0

def term (T : Module.End ℝ W) (n : ℕ) : Module.End ℝ W :=
  (n.factorial : ℝ)⁻¹ • T^n

def trunc (T : Module.End ℝ W) (n : ℕ) : Module.End ℝ W :=
  ∑ j ∈ Finset.range n, term T j

@[simp] theorem term_zero (T : Module.End ℝ W) (x : W) : term T 0 x = x := by
  simp [term]

@[simp] theorem term_one (T : Module.End ℝ W) (x : W) : term T 1 x = T x := by
  simp [term]

@[simp] theorem trunc_zero (T : Module.End ℝ W) (x : W) : trunc T 0 x = 0 := by
  simp [trunc]

theorem trunc_succ (T : Module.End ℝ W) (n : ℕ) (x : W) :
    trunc T (n+1) x = trunc T n x + term T n x := by
  rw [trunc,trunc,Finset.sum_range_succ,LinearMap.add_apply]

theorem term_succ (T : Module.End ℝ W) (n : ℕ) (x : W) :
    ((n : ℝ)+1) • term T (n+1) x = T (term T n x) := by
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [term,term,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,pow_succ',
    mul_apply_eq_comp,smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  congr 1
  field_simp

theorem vanish (hn : (T^n) x = 0) (hm : n ≤ m) : (T^m) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm,pow_add,mul_apply_eq_comp,hn,map_zero]

theorem trunc_stable (hn : (T^n) x = 0) (hm : n ≤ m) :
    trunc T m x = trunc T n x := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [trunc_succ,ih,term,LinearMap.smul_apply,vanish hn hm,smul_zero,add_zero]

def value (h : Nil T) (x : W) : W := trunc T (h x).choose x

theorem value_eq (h : Nil T) (hn : (T^n) x = 0) : value h x = trunc T n x := by
  unfold value
  rcases le_total (h x).choose n with he|he
  · exact (trunc_stable (h x).choose_spec he).symm
  exact trunc_stable hn he

def exp (h : Nil T) : Module.End ℝ W where
  toFun := value h
  map_add' x y := by
    obtain ⟨n,hx⟩ := h x
    obtain ⟨m,hy⟩ := h y
    have hu := vanish hx (le_max_left n m)
    have hv := vanish hy (le_max_right n m)
    rw [value_eq h (show (T^(max n m)) (x+y) = 0 by rw [map_add,hu,hv,zero_add]),
      value_eq h hu,value_eq h hv,map_add]
  map_smul' a x := by
    obtain ⟨n,hx⟩ := h x
    rw [value_eq h (show (T^n) (a • x) = 0 by rw [map_smul,hx,smul_zero]),
      value_eq h hx,map_smul,RingHom.id_apply]

theorem exp_eq (h : Nil T) (hn : (T^n) x = 0) : exp h x = trunc T n x :=
  value_eq h hn

theorem exp_fixed (h : Nil T) (hx : T x = 0) : exp h x = x := by
  rw [exp_eq h (show (T^1) x = 0 by rw [pow_one,hx])]
  simp [trunc]


end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
