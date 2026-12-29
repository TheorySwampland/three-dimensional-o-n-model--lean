module

public import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Defs

/-! Two outer factors that commute with the opposite operator can be moved
to both ends of an alternating product. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical

variable {M : Type*} [Monoid M] {A B R S : M}

private theorem gather {x y z : M} (hx : Commute x R ∧ Commute x S) (hy : Commute y R ∧ Commute y S)
    (hz : Commute z R ∧ Commute z S) (hRS : Commute R S) (hRB : Commute R B) (hSA : Commute S A) :
    x * (R * A * R) * y * (S * B * S) * z = R * S * (x * A * y * B * z) * (R * S) := by
  have h₁ : Commute R (y * S * B) := (hy.1.symm.mul_right hRS).mul_right hRB
  have h₂ : Commute (x * A * y) S := (hx.2.mul_left hSA.symm).mul_left hy.2
  have h₃ : Commute (R * S) z := hz.1.symm.mul_left hz.2.symm
  calc
    _ = x * R * A * (R * (y * S * B)) * (S * z) := by simp only [mul_assoc]
    _ = R * x * A * (y * S * B * R) * (S * z) := by rw [hx.1.eq, h₁.eq]
    _ = R * (x * A * y * S) * B * (R * S * z) := by simp only [mul_assoc]
    _ = R * (S * (x * A * y)) * B * (z * (R * S)) := by rw [h₂.eq, h₃.eq]
    _ = _ := by simp only [mul_assoc]

/-- An exchange of A and B between six factors passes to their products
with commuting clips on both sides. -/
theorem exchange (hRS : Commute R S) (hRB : Commute R B) (hSA : Commute S A) (L : Fin 6 → M)
    (hR : ∀ i, Commute (L i) R) (hS : ∀ i, Commute (L i) S)
    (h : L 0 * A * L 1 * B * L 2 = L 3 * B * L 4 * A * L 5) :
    L 0 * (R * A * R) * L 1 * (S * B * S) * L 2 = L 3 * (S * B * S) * L 4 * (R * A * R) * L 5 := by
  rw [gather ⟨hR 0, hS 0⟩ ⟨hR 1, hS 1⟩ ⟨hR 2, hS 2⟩ hRS hRB hSA,
    gather ⟨hS 3, hR 3⟩ ⟨hS 4, hR 4⟩ ⟨hS 5, hR 5⟩ hRS.symm hSA hRB, h, hRS.eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Physical
end
