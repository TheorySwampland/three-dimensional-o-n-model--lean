module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Definition
import Mathlib.Tactic.Ring

/-! The second derivative of the record has a diagonal subtraction,
indexed by observations even when observed sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

private theorem square_diag {I : Type} [Fintype I] [DecidableEq I] (a v z : I → ℝ) :
    (∑ i, a i * z i)^2 - (∑ i, v i ^ 2 * z i ^ 2) =
      ∑ i, ∑ j, (a i * a j - if i = j then v i ^ 2 else 0) * z i * z j := by
  rw [sq, Finset.sum_mul_sum]
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)

variable {V T : Type} [DecidableEq T] {N : ℕ+}

theorem score_square (f : (V → SpinSpace N) → ℝ) (ℓ : T → V) (b c : Fin N)
    (S : Finset T) (x d v : S → ℝ) (y : V → SpinSpace N) :
    let α (i : S) := (x i - y (ℓ i) c) * v i - d i
    f y * (D ℓ b c S x d v y ^ 2 - R ℓ b S v y) =
      ∑ i : S, ∑ j : S, f y * (α i * α j - if i = j then v i ^ 2 else 0) *
        y (ℓ i) b * y (ℓ j) b := by
  intro α
  have he : D ℓ b c S x d v y ^ 2 - R ℓ b S v y =
      ∑ i : S, ∑ j : S, (α i * α j - if i = j then v i ^ 2 else 0) *
        y (ℓ i) b * y (ℓ j) b := square_diag α v (fun i => y (ℓ i) b)
  rw [he]
  simp only [Finset.mul_sum, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
