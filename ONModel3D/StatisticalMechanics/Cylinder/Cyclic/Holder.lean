module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Definition
import Mathlib.Tactic

/-! Schatten Hölder for any word of at least two real square factors. The intermediate products use exponents at least two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem list_nonneg (p : ℝ) (l : List (Matrix I I ℝ)) :
    0 ≤ (l.map (Schatten.norm p)).prod := by
  refine List.prod_nonneg fun b hb => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  exact Schatten.norm_nonneg _ _

theorem norm_list (m : ℕ) (l : List (Matrix I I ℝ)) (hl : 0 < l.length) (hm : l.length < m) :
    Schatten.norm (m / (l.length : ℝ)) l.prod ≤ (l.map (Schatten.norm m)).prod := by
  generalize he : l.length = n at *
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hs : n = 1
    · rw [hs] at he ⊢
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp he
      simp
    let a := l.take (n / 2)
    let b := l.drop (n / 2)
    have hab : a ++ b = l := List.take_append_drop _ _
    have ha : a.length = n / 2 := by
      rw [show a = l.take (n / 2) from rfl, List.length_take, he, min_eq_left (by omega)]
    have hb : b.length = n - n / 2 := by
      rw [show b = l.drop (n / 2) from rfl, List.length_drop, he]
    have hp : 2 ≤ m / (a.length : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < a.length by omega))]
      exact_mod_cast (show 2 * a.length ≤ m by omega)
    have hq : 2 ≤ m / (b.length : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < b.length by omega))]
      exact_mod_cast (show 2 * b.length ≤ m by omega)
    have hr : 1 / (m / (n : ℝ)) = 1 / (m / (a.length : ℝ)) + 1 / (m / (b.length : ℝ)) := by
      simp only [one_div, inv_div, ← add_div]
      rw [← Nat.cast_add, show a.length + b.length = n by omega]
    have h₁ := ih a.length (by omega) a rfl (by omega) (by omega)
    have h₂ := ih b.length (by omega) b rfl (by omega) (by omega)
    rw [← hab, List.prod_append, List.map_append, List.prod_append]
    exact (Schatten.norm_mul_le hp hq hr _ _).trans
      (mul_le_mul h₁ h₂ (Schatten.norm_nonneg _ _) (list_nonneg _ _))

theorem trace_list (l : List (Matrix I I ℝ)) (hm : 2 ≤ m) (he : l.length = m) :
    |l.prod.trace| ≤ (l.map (Schatten.norm m)).prod := by
  cases l with
  | nil => simp at he; omega
  | cons a t =>
    rw [List.length_cons] at he
    have ht : 0 < t.length := by omega
    have h : Real.HolderConjugate m (m / (t.length : ℝ)) := by
      rw [Real.holderConjugate_iff, inv_div]
      refine ⟨by exact_mod_cast (show 1 < m by omega), ?_⟩
      rw [← one_div, ← add_div, add_comm, ← Nat.cast_succ, Nat.succ_eq_add_one, he, div_self]
      exact_mod_cast (show m ≠ 0 by omega)
    have ha := Schatten.abs_trace_le h aᵀ t.prod
    rw [transpose_transpose, Schatten.norm_transpose (by exact_mod_cast (show 1 ≤ m by omega))] at ha
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact ha.trans (mul_le_mul_of_nonneg_left (norm_list m t ht (by omega))
      (Schatten.norm_nonneg _ _))

theorem holder (hm : 2 ≤ m) (A : Fin m → Matrix I I ℝ) :
    |(List.ofFn A).prod.trace| ≤ ∏ i, Schatten.norm m (A i) := by
  have h := trace_list (List.ofFn A) hm List.length_ofFn
  rw [List.map_ofFn, List.prod_ofFn] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
