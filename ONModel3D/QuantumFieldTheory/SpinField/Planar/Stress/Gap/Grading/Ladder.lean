module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Weight
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Termination of the rotation ladder

Starting at any weight, move up until the squared Casimir bound stops
the ladder. Reverse that top weight and move up again. Both endpoints
solve the same quadratic equation and their sum is a natural number.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}
variable {β t : ℝ}

theorem Pair.step (hp : A.Pair β t x y) (h : A.Law)
    (he : A.T 0 x + A.T 1 y ≠ 0 ∨ A.T 0 y - A.T 1 x ≠ 0) :
    A.Pair β (t+1) (A.T 0 x + A.T 1 y) (A.T 0 y - A.T 1 x) := by
  refine ⟨?_,?_,?_,?_,he⟩
  · rw [← casimirMap_apply,map_add,casimirMap_apply,casimirMap_apply,h.casimir_T,
      h.casimir_T,hp.left,hp.right,map_smul,map_smul,smul_add]
  · rw [← casimirMap_apply,map_sub,casimirMap_apply,casimirMap_apply,h.casimir_T,
      h.casimir_T,hp.left,hp.right,map_smul,map_smul,smul_sub]
  · rw [map_add,h.swap 0 2,h.swap 1 2,hp.first,hp.second,map_neg,map_smul,map_smul]
    simp only [M,LinearMap.neg_apply]
    module
  · rw [map_sub,h.swap 0 2,h.swap 1 2,hp.first,hp.second,map_neg,map_smul,map_smul]
    simp only [M,LinearMap.neg_apply]
    module

theorem Pair.top (hp : A.Pair β t x y) (hb : A.Radial B) (h : A.Law)
    (ht : β < (t+1)^2) : A.T 0 x + A.T 1 y = 0 ∧ A.T 0 y - A.T 1 x = 0 := by
  by_contra he
  exact ht.not_ge (Weight.bound ⟨_, _, hp.step h (not_and_or.mp he)⟩ hb h)

theorem Weight.step (hw : A.Weight β t) (h : A.Law) :
    β = t*(t+1) ∨ A.Weight β (t+1) := by
  obtain ⟨x,y,hp⟩ := hw
  by_cases he : A.T 0 x + A.T 1 y ≠ 0 ∨ A.T 0 y - A.T 1 x ≠ 0
  · exact Or.inr ⟨_, _, hp.step h he⟩
  push Not at he
  exact Or.inl (hp.terminal h he.1 he.2)

theorem Weight.top (hw : A.Weight β t) (hb : A.Radial B) (h : A.Law) :
    ∃ n : ℕ, A.Weight β (t+n) ∧ β = (t+n)*(t+n+1) := by
  by_contra! hn
  have all (n : ℕ) : A.Weight β (t+n) := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (ih.step h).resolve_left (hn n ih)
  obtain ⟨n,hn'⟩ := exists_nat_gt (β-t+1)
  have he := (all n).bound hb h
  nlinarith [sq_nonneg (t+(n:ℝ)-1)]

theorem Weight.label (hw : A.Weight β t) (hb : A.Radial B) (h : A.Law) :
    ∃ m : ℕ, β = ((m:ℝ)/2)*((m:ℝ)/2+1) := by
  obtain ⟨n,hn,he⟩ := hw.top hb h
  obtain ⟨m,_,hf⟩ := hn.neg.top hb h
  have hz : ((m : ℝ)+1)*(2*(t+n)-m) = 0 := by
    linarith only [he,hf]
  have hv : 2*(t+n)-m = 0 := (mul_eq_zero.mp hz).resolve_left
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'
  have ht : t+n = (m:ℝ)/2 := by linarith only [hv]
  exact ⟨m,by rw [he,ht]⟩


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
