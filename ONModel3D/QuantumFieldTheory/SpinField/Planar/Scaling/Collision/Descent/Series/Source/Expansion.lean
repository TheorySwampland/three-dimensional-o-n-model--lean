module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Definition
import Mathlib.Data.Nat.Choose.Sum

/-! Add identical first-order factors on either side of a word.
The two inserted lists need no permutation or neutrality assumption. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

variable {I : Type} {W : I → Prop} {F : Data I}

theorem gen_append (F : Data I) (l t : List (Factor I)) (p n : List I) :
    gen (gen F t) l p n = gen F (l ++ t) p n := by
  induction l generalizing p n with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨a, _|_,x⟩ <;> simp only [gen,List.cons_append,ih]

theorem HalfPlane.gen (h : HalfPlane W F) {l : List (Factor I)} (hl : Allowed W l) :
    HalfPlane W (Stable.gen F l) := by
  intro t p n ht hp hn x hx
  simp only [gen_append]
  refine h (t ++ l) p n ?_ hp hn x hx
  intro a ha
  exact (List.mem_append.mp ha).elim (ht a) (hl a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable

variable {I : Type} {m : ℕ} {F : Data I}

/-- Identical signed slots give the ordinary binomial expansion. -/
theorem gen_replicate (F : Data I) (sign : Bool) (x : I) (a : ℂ) (N : ℕ) (p n : List I) :
    gen F (List.replicate N (a,sign,x)) p n = ∑ i ∈ Finset.range (N+1),
      (N.choose i : ℂ) * (a^i * Descent.insert F sign x i p n) := by
  induction N generalizing p n with
  | zero => cases sign <;> simp [gen,Descent.insert]
  | succ N ih =>
    rw [List.replicate_succ,Finset.sum_choose_succ_mul
      (fun i _ => a^i * Descent.insert F sign x i p n) N]
    cases sign <;> rw [gen,ih,ih,Finset.mul_sum] <;>
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_) <;>
      simp [Descent.insert,List.replicate_succ',pow_succ] <;> ring

theorem Capped.insert_zero (hc : Capped m F) (sign : Bool) (x : I)
    {i : ℕ} (hi : m < i) (p n : List I) : Descent.insert F sign x i p n = 0 := by
  cases sign <;> simp only [Descent.insert,Bool.false_eq_true,↓reduceIte] <;>
    apply hc <;> simp only [List.length_append,List.length_replicate] <;> omega

theorem Capped.addSource (hc : Capped m F) (sign : Bool) (x : I) (a : ℂ) :
    Capped m (Descent.addSource m F sign x a) := by
  intro p n hn
  refine Finset.sum_eq_zero fun i _ => ?_
  refine mul_eq_zero_of_right _ ?_
  cases sign <;> simp only [Descent.insert,Bool.false_eq_true,↓reduceIte] <;>
    apply hc <;> simp only [List.length_append,List.length_replicate] <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
