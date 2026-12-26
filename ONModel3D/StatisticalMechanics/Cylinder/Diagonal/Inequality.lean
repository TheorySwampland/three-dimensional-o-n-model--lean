module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Ring
import Mathlib.Tactic

/-! Two finite trace inequalities: removing a closing permutation at even length, and doubling the ordinary period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable {X : Type} [Fintype X] {n : ℕ}

theorem entry_sq (A : Matrix X X ℝ) (ha : Aᵀ = A) (s t : X) :
    (A*A) s t ^ 2 ≤ (A*A) s s * (A*A) t t := by
  have he : ∀ i j, A i j = A j i := fun i j =>
    congrArg (fun B => B j i) ha
  simp only [Matrix.mul_apply]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => A s i) (fun i => A t i)
  simpa only [sq (A _ _), he s, he t] using h

theorem seam_le (A : Matrix X X ℝ) (ha : Aᵀ = A) (e : X ≃ X) :
    (∑ s, (A*A) s (e s)) ≤ (A*A).trace := by
  have h := fun s => entry_sq A ha s (e s)
  have hu (s : X) : (A*A) s (e s) ≤ ((A*A) s s + (A*A) (e s) (e s)) / 2 := by
    have h' (x : X) : 0 ≤ (A*A) x x := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun t _ => by
        have he : A t x = A x t := congrArg (fun B => B x t) ha
        rw [he]
        exact mul_self_nonneg _
    have hh := h s
    have hk := sq_nonneg ((A*A) s s - (A*A) (e s) (e s))
    have hl := h' s
    have hr := h' (e s)
    nlinarith
  refine (Finset.sum_le_sum (fun s _ => hu s)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, e.sum_comp (fun s => (A*A) s s)]
  change _ = ∑ s, (A*A) s s
  ring

variable [DecidableEq X]

theorem even_seam_le (A : Matrix X X ℝ) (ha : Aᵀ = A) (e : X ≃ X) (hn : Even n) :
    (∑ s, (A^n) s (e s)) ≤ (A^n).trace := by
  obtain ⟨m, rfl⟩ := hn
  rw [pow_add]
  exact seam_le (A^m) (by rw [Matrix.transpose_pow, ha]) e

theorem even_double_le (A : Matrix X X ℝ) (ha : Aᵀ = A) (hn : Even n) :
    (A^(2*n)).trace ≤ (A^n).trace ^ 2 := by
  have hs (s t : X) : (A^n) s t ^ 2 ≤ (A^n) s s * (A^n) t t := by
    obtain ⟨m, rfl⟩ := hn
    rw [pow_add]
    exact entry_sq (A^m) (by rw [Matrix.transpose_pow, ha]) s t
  have he : (A^n)ᵀ = A^n := by rw [Matrix.transpose_pow, ha]
  rw [two_mul, pow_add, sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  have hv : (A^n) t s = (A^n) s t := congrArg (fun B => B s t) he
  rw [hv, ← sq, mul_comm]
  exact hs s t

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
