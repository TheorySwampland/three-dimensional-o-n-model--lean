module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Shift
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conjugation through a terminating exponential

If the first and second commutators of T with X are Y and 2Z and
the third vanishes, the conjugated operator is X+Y+Z.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Shift

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {T X Y Z : Module.End ℝ W} {x : W} {m n : ℕ}

structure Bracket (T X Y Z : Module.End ℝ W) : Prop where
  first : ∀ x, T (X x) = X (T x) + Y x
  second : ∀ x, T (Y x) = Y (T x) + (2 : ℝ) • Z x
  third : ∀ x, T (Z x) = Z (T x)

theorem Bracket.term (h : Bracket T X Y Z) (n : ℕ) (x : W) :
    term T (n+2) (X x) = X (term T (n+2) x) + Y (term T (n+1) x) + Z (term T n x) := by
  induction n with
  | zero =>
    apply smul_right_injective W (by norm_num : ((1 : ℕ) : ℝ) + 1 ≠ 0)
    dsimp only
    rw [term_succ,term_one,h.first,map_add,h.first,h.second,
      smul_add,smul_add,← map_smul X,term_succ,term_one,term_zero]
    push_cast
    module
  | succ n ih =>
    apply smul_right_injective W (by positivity : ((n+2 : ℕ) : ℝ) + 1 ≠ 0)
    dsimp only
    rw [term_succ,ih,map_add,map_add,h.first,h.second,h.third,smul_add,smul_add,
      ← map_smul X,term_succ,← term_succ T (n+1),← term_succ T n,map_smul,map_smul]
    push_cast
    module

theorem Bracket.truncated (h : Bracket T X Y Z) (n : ℕ) (x : W) :
    trunc T (n+2) (X x) =
      X (trunc T (n+2) x) + Y (trunc T (n+1) x) + Z (trunc T n x) := by
  induction n with
  | zero =>
    simp only [trunc_succ,trunc_zero,term_zero,term_one,zero_add,map_zero,add_zero,
      h.first,map_add,add_assoc]
  | succ n ih =>
    rw [trunc_succ T (n+2) (X x),ih,h.term,trunc_succ T (n+2) x,
      trunc_succ T (n+1) x,trunc_succ T n x]
    simp only [map_add]
    module

theorem Bracket.conjugate (h : Bracket T X Y Z) (ht : Nil T) (x : W) :
    exp ht (X x) = X (exp ht x) + Y (exp ht x) + Z (exp ht x) := by
  obtain ⟨i,hi⟩ := ht x
  obtain ⟨j,hj⟩ := ht (X x)
  let n := max i j
  have hx : (T^n) x = 0 := vanish hi (le_max_left _ _)
  have hy : (T^(n+2)) (X x) = 0 := vanish hj ((le_max_right _ _).trans (Nat.le_add_right n _))
  rw [exp_eq ht hy,h.truncated,exp_eq ht hx,trunc_stable hx (Nat.le_add_right n 2),
    trunc_stable hx (Nat.le_add_right n 1)]


end Shift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
