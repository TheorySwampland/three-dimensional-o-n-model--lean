module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Chain
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Norm control of ordered words

Inserting a bounded magnetic observable at each letter gives at most
its normalization factor per letter. Removing one spectral cutoff
per gap costs only a linear factor in the number of letters.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

variable {α M : Type*} [NormedRing M] {A : α → M} {T S : α → α → M}
    {U ε : ℝ} {p : List α}

theorem chain_norm (hp : p ≠ []) (hu : 0 ≤ U) (ha : ∀ a ∈ p, ‖A a‖ ≤ U)
    (ht : p.Pairwise (fun i j => ‖T i j‖ ≤ 1)) :
    ‖chain A T p‖ ≤ U ^ p.length := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a p ih =>
    rw [List.length_cons, pow_succ']
    have he := ha a List.mem_cons_self
    cases p with
    | nil => simpa using he
    | cons b p =>
      rw [List.pairwise_cons] at ht
      have hs := ih (by simp) (fun i hi => ha i (List.mem_cons_of_mem _ hi)) ht.2
      rw [chain_pair]
      exact (norm_mul_le _ _).trans (mul_le_mul he ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ht.1 b List.mem_cons_self)).trans hs))
        (norm_nonneg _) hu)

private theorem linked {a x y u v : M} {B E : ℝ}
    (ha : ‖a‖ ≤ U) (hu : 0 ≤ U) (hx : ‖x‖ ≤ 1) (hy : ‖v‖ ≤ B)
    (ht : ‖x - y‖ ≤ ε) (hε : 0 ≤ ε) (he : ‖u - v‖ ≤ E) :
    ‖a * (x * u) - a * (y * v)‖ ≤ U * (E + ε * B) := by
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans (mul_le_mul ha ?_ (norm_nonneg _) hu)
  rw [show x * u - y * v = x * (u-v) + (x-y) * v by rw [mul_sub, sub_mul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans (mul_le_mul ht hy (norm_nonneg _) hε)))
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans he

theorem chain_error (hu : 0 ≤ U) (hε : 0 ≤ ε) (ha : ∀ a ∈ p, ‖A a‖ ≤ U)
    (ht : p.Pairwise (fun i j => ‖T i j‖ ≤ 1))
    (hs : p.Pairwise (fun i j => ‖S i j‖ ≤ 1))
    (he : p.Pairwise (fun i j => ‖T i j - S i j‖ ≤ ε)) :
    ‖chain A T p - chain A S p‖ ≤ (p.length : ℝ) * U^p.length * ε := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have hm := ha a List.mem_cons_self
    cases p with
    | nil =>
      rw [chain_single, chain_single, sub_self, norm_zero]
      positivity
    | cons b p =>
      rw [List.pairwise_cons] at ht hs he
      have ha' := fun i (hi : i ∈ b :: p) => ha i (List.mem_cons_of_mem _ hi)
      have he' := ih ha' ht.2 hs.2 he.2
      have hs' := chain_norm (by simp) hu ha' hs.2
      rw [chain_pair, chain_pair, List.length_cons, Nat.cast_succ, pow_succ']
      exact (linked hm hu (ht.1 b List.mem_cons_self) hs'
        (he.1 b List.mem_cons_self) hε he').trans_eq (by ring)

theorem chain_holo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAlgebra ℂ M] (A : α → M) (T : E → α → α → M)
    (hd : ∀ i j, Differentiable ℂ (fun z => T z i j)) (p : List α) :
    Differentiable ℂ (fun z => chain A (T z) p) := by
  induction p with
  | nil => exact differentiable_const _
  | cons a p ih =>
    cases p with
    | nil => exact differentiable_const _
    | cons b p => exact (differentiable_const _).mul ((hd a b).mul ih)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
