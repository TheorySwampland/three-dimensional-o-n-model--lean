module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Cube
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The six face diagonals as a tensor

The two antipodal pairs in a coordinate plane give an even sum and an
odd difference. The even sum labels the omitted axis. The odd difference
labels the two axes in the plane.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

namespace Face

def pair (σ : SpinConfiguration 2) (x : Site) : ℝ :=
  ⟪(σ x).val, (σ (-x)).val⟫_ℝ

private theorem pair_neg (σ : SpinConfiguration 2) (x : Site) :
    pair σ (-x) = pair σ x := by
  unfold pair
  rw [neg_neg, real_inner_comm]

def step (m : ℕ) (i : Fin 3) : Site := Pi.single i (m : ℤ)

def even (m : ℕ) (σ : SpinConfiguration 2) (i j : Fin 3) : ℝ :=
  pair σ (step m i + step m j) + pair σ (step m i - step m j)

def odd (m : ℕ) (σ : SpinConfiguration 2) (i j : Fin 3) : ℝ :=
  (pair σ (step m i + step m j) - pair σ (step m i - step m j)) / 2

private theorem even_comm (m : ℕ) (σ : SpinConfiguration 2) (i j : Fin 3) :
    even m σ i j = even m σ j i := by
  unfold even
  rw [add_comm (step m i), ← neg_sub (step m j) (step m i), pair_neg]

private theorem odd_comm (m : ℕ) (σ : SpinConfiguration 2) (i j : Fin 3) :
    odd m σ i j = odd m σ j i := by
  unfold odd
  rw [add_comm (step m i), ← neg_sub (step m j) (step m i), pair_neg]

private theorem pair_cubic (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (x : Site) :
    pair (σ ∘ signedPermutation π (direction ∘ s)) x =
      pair σ (signedPermutation π (direction ∘ s) x) := by
  have hn : signedPermutation π (direction ∘ s) (-x) =
      -signedPermutation π (direction ∘ s) x := by
    funext k
    simp [signedPermutation]
  simp only [pair, Function.comp_apply, hn]

private theorem step_cubic (m : ℕ) (i : Fin 3) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) :
    signedPermutation π (direction ∘ s) (step m i) =
      if s (π.symm i) then step m (π.symm i) else -step m (π.symm i) := by
  funext k
  by_cases hk : k = π.symm i
  · subst k
    cases h : s (π.symm i) <;> simp [signedPermutation, step, h, direction]
  · have hi : π k ≠ i := mt (Equiv.eq_symm_apply π).mpr hk
    split <;> simp [signedPermutation, step, hi, hk]

private theorem face_cubic (m : ℕ) (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (i j : Fin 3) :
    even m (σ ∘ signedPermutation π (direction ∘ s)) i j = even m σ (π.symm i) (π.symm j) ∧
    odd m (σ ∘ signedPermutation π (direction ∘ s)) i j =
      (direction (s (π.symm i)) : ℝ) * (direction (s (π.symm j)) : ℝ) *
        odd m σ (π.symm i) (π.symm j) := by
  have ha (x y : Site) : signedPermutation π (direction ∘ s) (x + y) =
      signedPermutation π (direction ∘ s) x + signedPermutation π (direction ∘ s) y := by
    funext k
    simp [signedPermutation, mul_add]
  have hs (x y : Site) : signedPermutation π (direction ∘ s) (x - y) =
      signedPermutation π (direction ∘ s) x - signedPermutation π (direction ∘ s) y := by
    funext k
    simp [signedPermutation, mul_sub]
  simp only [even, odd, pair_cubic, ha, hs, step_cubic]
  have hp (x y : Site) : pair σ (-x + y) = pair σ (x + -y) := by
    rw [← pair_neg σ (-x + y), neg_add, neg_neg]
  cases s (π.symm i) <;> cases s (π.symm j) <;>
    simp only [direction, Bool.false_eq_true, ite_false, ite_true, Int.cast_neg, Int.cast_one,
      sub_eq_add_neg, neg_neg, hp] <;>
    constructor <;> first | exact True.intro | ring

def faceSum (m : ℕ) (σ : SpinConfiguration 2) (k : Fin 3) : ℝ :=
  even m σ (axes k).1 (axes k).2

private theorem faceSum_cubic (m : ℕ) (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (k : Fin 3) :
    faceSum m (σ ∘ signedPermutation π (direction ∘ s)) k = faceSum m σ (π.symm k) := by
  have distinct : ∀ l : Fin 3, (axes l).1 ≠ l ∧ (axes l).2 ≠ l ∧ (axes l).1 ≠ (axes l).2 := by
    decide
  have ordered : ∀ i j l : Fin 3, i ≠ l → j ≠ l → i ≠ j →
      (i = (axes l).1 ∧ j = (axes l).2) ∨ (i = (axes l).2 ∧ j = (axes l).1) := by
    decide
  obtain ⟨hi, hj, hij⟩ := distinct k
  unfold faceSum
  rw [(face_cubic m σ π s _ _).1]
  rcases ordered _ _ _ (π.symm.injective.ne hi) (π.symm.injective.ne hj)
      (π.symm.injective.ne hij) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, even_comm]

/-- Unnormalized lattice tensor obtained from the six antipodal pairs of
face diagonals. The subtracted diagonal is the sum on the normal face. -/
def tensor (m : ℕ) (σ : SpinConfiguration 2) : Tensor :=
  Matrix.of fun i j =>
    if i = j then (∑ k, faceSum m σ k) / 3 - faceSum m σ i else odd m σ i j

theorem tensor_symmetric (m : ℕ) (σ : SpinConfiguration 2) : (tensor m σ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hij : i = j
  · rw [hij]
  · simp only [tensor, Matrix.of_apply, ite_eq_right hij, ite_eq_right (Ne.symm hij), odd_comm m σ j i]

theorem tensor_traceless (m : ℕ) (σ : SpinConfiguration 2) : (tensor m σ).trace = 0 := by
  simp [Matrix.trace_fin_three, tensor, Fin.sum_univ_three]
  ring

theorem tensor_cubic (m : ℕ) : CubicTensor (tensor m) := by
  intro σ π s i j
  by_cases hij : i = j
  · subst j
    have hs : (direction (s (π.symm i)) : ℝ) ^ 2 = 1 := by
      cases s (π.symm i) <;> norm_num [direction]
    simp only [tensor, Matrix.of_apply, ite_true, faceSum_cubic, ← pow_two, hs, one_mul]
    rw [Equiv.sum_comp π.symm (faceSum m σ)]
  · simp only [tensor, Matrix.of_apply, ite_eq_right hij, ite_eq_right (π.symm.injective.ne hij)]
    exact (face_cubic m σ π s i j).2

/-- For symmetric polarizations the six-pair weighted sum equals the
Frobenius contraction with the traceless matrix. -/
theorem contraction_tensor (m : ℕ) (σ : SpinConfiguration 2) (A : Tensor) (hA : A.IsSymm) :
    contraction A (tensor m σ) =
      ∑ k : Fin 3, ∑ b : Bool, weight A k b * pair σ (offset m k b) := by
  simp [contraction, tensor, Fin.sum_univ_three, weight,
    Matrix.trace_fin_three, odd_comm m σ 1 0, odd_comm m σ 2 0, odd_comm m σ 2 1,
    hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]
  simp [faceSum, even, odd, step, axes, offset, direction, Pi.single_neg, sub_eq_add_neg]
  ring

end Face

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
