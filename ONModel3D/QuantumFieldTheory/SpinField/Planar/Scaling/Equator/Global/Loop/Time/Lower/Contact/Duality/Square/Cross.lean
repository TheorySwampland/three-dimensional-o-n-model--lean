module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Weighted.Pair
import Mathlib.Tactic.Ring

/-! Bilinear pairing identities for products of time-segment matrices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open scoped Kronecker ComplexConjugate

@[expose] def crossPair {I S : Type*} [Fintype S] (W : Matrix S S ℝ) (A B : S → Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ :=
  ∑ a, ∑ b, (W a b : ℂ) • (A a ⊗ₖ (B b).map (starRingEnd ℂ))

namespace Square

variable {I S : Type*} [Fintype S]

private def term (W : Matrix S S ℝ) (A B : S → Matrix I I ℂ) (u : S × S) :
    Matrix (I × I) (I × I) ℂ :=
  (W u.1 u.2 : ℂ) • (A u.1 ⊗ₖ (B u.2).map (starRingEnd ℂ))

theorem crossPair_mul_transpose [Fintype I] (W : Matrix S S ℝ) (A B C D : S → Matrix I I ℂ) :
    crossPair (W ⊗ₖ W) (fun a : S × S => A a.1 * (B a.2)ᵀ) (fun a => C a.1 * (D a.2)ᵀ) =
      crossPair W A C * (crossPair W B D)ᵀ := by
  have hsum (X Y : S → Matrix I I ℂ) : crossPair W X Y = ∑ a : S × S, term W X Y a := by
    rw [Fintype.sum_prod_type]
    rfl
  have hterm (a b : S × S) :
      Complex.ofReal ((W ⊗ₖ W) a b) •
        ((A a.1 * (B a.2)ᵀ) ⊗ₖ ((C b.1 * (D b.2)ᵀ).map (starRingEnd ℂ))) =
      term W A C (a.1,b.1) * (term W B D (a.2,b.2))ᵀ := by
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    simp only [term, Matrix.kronecker_apply, Complex.ofReal_mul, Matrix.map_mul, Matrix.transpose_map,
      Matrix.transpose_smul, ← Matrix.kroneckerMap_transpose, Matrix.mul_kronecker_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (W a₂ b₂ : ℂ)]
  calc
    _ = ∑ a : S × S, ∑ b : S × S, term W A C (a.1,b.1) * (term W B D (a.2,b.2))ᵀ := by
      unfold crossPair
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    _ = ∑ a : S × S, ∑ b : S × S, term W A C a * (term W B D b)ᵀ := by
      let f (a : (S × S) × (S × S)) := term W A C a.1 * (term W B D a.2)ᵀ
      let e := Equiv.prodProdProdComm S S S S
      calc
        _ = ∑ z, f (e z) := (Fintype.sum_prod_type (fun z => f (e z))).symm
        _ = ∑ z, f z := Equiv.sum_comp e f
        _ = _ := Fintype.sum_prod_type f
    _ = _ := by
      simp only [hsum, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_comm

private theorem reorder {T : Type*} (t : Finset T) (f : S → S → T → T → ℂ) :
    (∑ a, ∑ b, ∑ j ∈ t, ∑ r ∈ t, f a b j r) = ∑ j ∈ t, ∑ r ∈ t, ∑ a, ∑ b, f a b j r := by
  let G (g : S × S) (k : T × T) := f g.1 g.2 k.1 k.2
  calc
    _ = ∑ g : S × S, ∑ k ∈ t ×ˢ t, G g k := by
      simp only [Fintype.sum_prod_type, Finset.sum_product, G]
    _ = ∑ k ∈ t ×ˢ t, ∑ g : S × S, G g k := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, Finset.sum_product, G]

theorem crossPair_sum {T : Type*} (W : Matrix S S ℝ) (A B : T → S → Matrix I I ℂ)
    (t : Finset T) (p : T → ℂ) :
    crossPair W (fun a => ∑ j ∈ t, p j • A j a) (fun a => ∑ r ∈ t, p r • B r a) =
      ∑ j ∈ t, ∑ r ∈ t, (p j * star (p r)) • crossPair W (A j) (B r) := by
  ext ⟨i₁,i₂⟩ ⟨k₁,k₂⟩
  simp only [crossPair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply,
    Matrix.map_apply, map_sum, map_mul]
  let G (a b : S) (j r : T) :=
    (p j * (starRingEnd ℂ) (p r)) * ((W a b : ℂ) * (A j a i₁ k₁ * (starRingEnd ℂ) (B r b i₂ k₂)))
  calc
    _ = ∑ a, ∑ b, ∑ j ∈ t, ∑ r ∈ t, G a b j r := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, G]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    _ = ∑ j ∈ t, ∑ r ∈ t, ∑ a, ∑ b, G a b j r := reorder t G
    _ = _ := by simp only [G, Finset.mul_sum, starRingEnd_apply]

end Square
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
