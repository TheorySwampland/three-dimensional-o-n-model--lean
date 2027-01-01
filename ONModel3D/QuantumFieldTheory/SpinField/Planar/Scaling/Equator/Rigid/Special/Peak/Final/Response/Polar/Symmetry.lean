module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Adjacent

/-! Extend the first transposition to all permutations of smooth derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}


theorem swap_invariant (h : ContDiff ℝ ∞ f) (x : E) (v : Fin n → E)
    (i j : Fin n) :
    iteratedFDeriv ℝ n f x (v ∘ swap i j) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hs (v : Fin (n+1) → E) (p q : Fin n) :
        iteratedFDeriv ℝ (n+1) f x (v ∘ swap p.succ q.succ) =
        iteratedFDeriv ℝ (n+1) f x v := by
      have ht : Fin.tail (v ∘ swap p.succ q.succ) = Fin.tail v ∘ swap p q := by
        funext k
        simp only [Fin.tail,Function.comp_apply,swap_apply_def,Fin.succ_inj]
        split_ifs <;> rfl
      rw [peel h,peel h,ht,Function.comp_apply,swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
        show (fun y => iteratedFDeriv ℝ n f y (Fin.tail v ∘ swap p q)) =
          (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) from funext fun y => ih y _ p q]
    have hz (q : Fin n) :
        iteratedFDeriv ℝ (n+1) f x (v ∘ swap 0 q.succ) =
        iteratedFDeriv ℝ (n+1) f x v := by
      cases n with
      | zero => exact Fin.elim0 q
      | succ k =>
        let σ := swap (Fin.succ (0 : Fin (k+1))) q.succ
        have hσ : σ * swap 0 (Fin.succ 0) * σ = swap 0 q.succ := by
          rw [Equiv.mul_swap_eq_swap_mul σ 0 (Fin.succ 0),mul_assoc]
          unfold σ
          rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
            swap_apply_left,swap_mul_self,mul_one]
        rw [← hσ]
        exact (hs _ 0 q).trans ((adjacent h x (v ∘ σ)).trans (hs v 0 q))
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ q => exact hz q
    | succ p =>
      cases j using Fin.cases with
      | zero => rw [swap_comm]; exact hz p
      | succ q => exact hs v p q

theorem symmetry (h : ContDiff ℝ ∞ f) (x : E) (v : Fin n → E) (σ : Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction σ using Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j _ ih => exact (swap_invariant h x (v ∘ σ) i j).trans ih

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
