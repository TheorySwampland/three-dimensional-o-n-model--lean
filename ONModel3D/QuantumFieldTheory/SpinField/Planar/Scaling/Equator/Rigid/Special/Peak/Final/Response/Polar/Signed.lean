module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Diagonal
import Mathlib.Tactic.Positivity

/-! Each signed direction is a difference of two admissible positive
directions. No positivity is required of the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

open scoped Classical

variable (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (v : Fin n → E)


theorem signed (hs : ∀ (u : Fin n → E) (σ : Perm (Fin n)), T (u ∘ σ) = T u)
    {C : ℝ} (w : Fin n → E)
    (h : ∀ s t : Finset (Fin n), |T (fun _ => ∑ j ∈ t, s.piecewise v w j)| ≤ C) :
    |T (v-w)| ≤ 2^n * (2^n * C) := by
  rw [sub_eq_add_neg,T.map_add_univ]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (s : Finset (Fin n)) (_ : s ∈ (Finset.univ : Finset (Finset (Fin n)))) : |T (s.piecewise v (-w))| ≤ 2^n*C := by
    let c := fun i => if i ∈ s then (1:ℝ) else -1
    have he : s.piecewise v (-w) = fun i => c i • s.piecewise v w i := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi,c]
    rw [he,T.map_smul_univ,smul_eq_mul,abs_mul,Finset.abs_prod]
    have hc : ∀ j, |c j| = 1 := by intro j; unfold c; split <;> simp
    simp only [hc,prod_const_one,one_mul]
    exact price T _ (hs _) (h s)
  exact (sum_le_card_nsmul _ _ _ hh).trans_eq (by
    rw [nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat])

theorem scalar (d : ℝ) :
    |T (fun i => d • v i)| = |d|^n * |T v| := by
  rw [T.map_smul_univ (fun _ => d) v,smul_eq_mul,abs_mul,prod_const,card_univ,
    Fintype.card_fin,abs_pow]

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
