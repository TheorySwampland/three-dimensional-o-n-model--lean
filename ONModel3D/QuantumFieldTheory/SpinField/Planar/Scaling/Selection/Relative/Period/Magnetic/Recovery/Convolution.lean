module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Abel

/-! A recurrence with summable errors modulo an invariant subspace
has summable representatives when the operator powers are summable.
No completeness or closure of the subspace is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Filter Finset
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] E) (e : ℕ → E)

def forced (n : ℕ) := ∑ p ∈ antidiagonal n, (G^p.1) (e p.2)

theorem forced_zero : forced G e 0 = e 0 := by simp [forced]

theorem forced_succ (n : ℕ) : forced G e (n+1) = G (forced G e n) + e (n+1) := by
  rw [forced,Finset.Nat.sum_antidiagonal_succ,forced,map_sum,add_comm]
  simp only [pow_zero,one_apply_eq_self,pow_succ']
  rfl

theorem forced_summable (hG : Summable fun n : ℕ => ‖G^n‖)
    (he : Summable fun n => ‖e n‖) : Summable fun n => ‖forced G e n‖ := by
  have h₁ : Summable (fun n : ℕ => ‖‖G^n‖‖) := by simpa only [norm_norm] using hG
  have h₂ : Summable (fun n => ‖‖e n‖‖) := by simpa only [norm_norm] using he
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm h₁ h₂
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => (G^p.1).le_opNorm _)

variable (N : Submodule ℝ E) (x : ℕ → E)

def Small (N : Submodule ℝ E) (x : ℕ → E) : Prop :=
  ∃ y : ℕ → E, (Summable fun n => ‖y n‖) ∧ ∀ n, x n - y n ∈ N

theorem small_of_forced (hG : Summable fun n : ℕ => ‖G^n‖)
    (hN : ∀ v ∈ N, G v ∈ N) (he : Small N (fun n => x (n+1) - G (x n))) :
    Small N x := by
  obtain ⟨y,hy,hxy⟩ := he
  let f : ℕ → E := fun n => Nat.casesOn n (x 0) y
  have hf : Summable fun n => ‖f n‖ := (summable_nat_add_iff 1).mp hy
  refine ⟨forced G f,forced_summable G f hG hf,fun n => ?_⟩
  induction n with
  | zero => rw [forced_zero,show f 0 = x 0 from rfl,sub_self]; exact N.zero_mem
  | succ n ih =>
    rw [forced_succ,show f (n+1) = y n from rfl]
    have ht := N.add_mem (hxy n) (hN _ ih)
    dsimp only at ht
    rw [map_sub] at ht
    convert ht using 1
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
