module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Pairing
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! The diagonal part of the matrix-unit energy controls the least tensor degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

theorem Eigen.energy {x : Tensor N (Fin n)} (he : Eigen x c) :
    ∑ i, ∑ j, size (E j i x) = (c + n) * size x := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_sum, ← pairing_self, ← adjoint]
  unfold pairing
  rw [← sum_outer (fun p i j => conj (x p) * E i j (E j i x) p), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [← mul_sum, he p]
  ring

theorem diagonal_lower (x : Tensor N (Fin n)) (p : Fin n → Fin N) :
    (n:ℝ)^2 * ‖x p‖ ^ 2 ≤ N.val * ∑ i, ‖E i i x p‖ ^ 2 := by
  calc
    _ = ‖∑ i, E i i x p‖ ^ 2 := by simp [diagonal_sum, mul_pow]
    _ ≤ (∑ i, ‖E i i x p‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      simpa only [card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖E i i x p‖)

theorem diagonal_size (x : Tensor N (Fin n)) :
    (n:ℝ)^2 * size x ≤ N.val * ∑ i, size (E i i x) := by
  unfold size
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_le_sum fun p _ => diagonal_lower x p

theorem Eigen.lower {x : Tensor N (Fin n)} (he : Eigen x c) (hx : x ≠ 0) :
    (n : ℝ)^2 ≤ N.val * (c + n) := by
  apply le_of_mul_le_mul_right _ (size_pos hx)
  rw [mul_assoc, ← he.energy]
  refine (diagonal_size x).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum fun i _ => single_le_sum (f := fun j => size (E j i x))
    (fun _ _ => size_nonneg _) (mem_univ i)

theorem lower (hR : IsType R) (hc : HasCasimir R c) :
    (Degree.least hR : ℝ)^2 ≤ N.val * (c + Degree.least hR) := by
  obtain ⟨x, hx, he⟩ := exists_eigen hR hc
  exact he.lower hx

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
