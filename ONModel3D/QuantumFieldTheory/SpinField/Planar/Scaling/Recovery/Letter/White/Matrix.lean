module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Energy

/-! # Orthogonal white averages on arbitrary finite subcells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Matrix

variable {I : Type} (C : I → Finset Site) (A : Finset I)

def coefficient (i : I) : ℝ := (Real.sqrt (C i).card)⁻¹

theorem coefficient_mass (i : I) :
    ∑ _ : ↥(C i), coefficient C i ^ 2 ≤ 1 := by
  simp only [coefficient, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases h : ((C i).card:ℝ) = 0
  · simp [h]
  rw [mul_inv_cancel₀ h]


def matrix : Matrix (Row C A × Fin 2) (I × Fin 2) ℝ :=
  Matrix.of fun k u =>
    if (k.1.1.val,k.2) = u then coefficient C k.1.1.val else 0

theorem matrix_apply (k : Row C A × Fin 2) (u : I × Fin 2) :
    matrix C A k u =
      if (k.1.1.val,k.2) = u then coefficient C k.1.1.val else 0 := rfl

theorem transpose_mulVec (F : Row C A × Fin 2 → ℝ) (u : I × Fin 2) :
    ((matrix C A)ᵀ *ᵥ F) u =
      if h : u.1 ∈ A then
        ∑ x : ↥(C u.1), coefficient C u.1 * F (⟨⟨u.1,h⟩,x⟩,u.2)
      else 0 := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sigma]
  by_cases hu : u.1 ∈ A
  · rw [dite_eq_left hu,Fintype.sum_eq_single (⟨u.1,hu⟩ : ↥A)]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_eq_single u.2]
      · simp only [transpose_apply,matrix_apply,Prod.mk.eta,ite_true]
      · intro c hc
        have he : (u.1,c) ≠ u := fun h => hc (congrArg Prod.snd h)
        simp only [transpose_apply,matrix_apply,ite_eq_right he,zero_mul]
    · intro i hi
      have he (c : Fin 2) : (i.val,c) ≠ u :=
        fun h => hi (Subtype.ext (congrArg Prod.fst h))
      simp only [transpose_apply,matrix_apply,ite_eq_right (he _),zero_mul,Finset.sum_const_zero]
  · rw [dite_eq_right hu]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he (c : Fin 2) : (i.val,c) ≠ u :=
      fun h => hu ((congrArg Prod.fst h : i.val = u.1) ▸ i.property)
    simp only [transpose_apply,matrix_apply,ite_eq_right (he _),zero_mul,Finset.sum_const_zero]

theorem off_diagonal (u v : I × Fin 2) (hne : u ≠ v) :
    ((matrix C A)ᵀ * matrix C A) u v = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [transpose_apply,matrix_apply,matrix_apply]
  split
  · rename_i hu
    rw [ite_eq_right (show (k.1.1.val,k.2) ≠ v from fun h => hne (hu.symm.trans h)),mul_zero]
  · rw [zero_mul]

theorem diagonal_eq (u : I × Fin 2) :
    ((matrix C A)ᵀ * matrix C A) u u =
      if u.1 ∈ A then ∑ _ : ↥(C u.1), coefficient C u.1 ^ 2 else 0 := by
  change ((matrix C A)ᵀ *ᵥ (fun k => matrix C A k u)) u = _
  rw [transpose_mulVec]
  by_cases hu : u.1 ∈ A
  · rw [dite_eq_left hu,ite_eq_left hu]
    simp only [matrix_apply,Prod.mk.eta,ite_true,sq]
  rw [dite_eq_right hu,ite_eq_right hu]

theorem diagonal_le (u : I × Fin 2) :
    ((matrix C A)ᵀ * matrix C A) u u ≤ 1 := by
  rw [diagonal_eq]
  split
  · exact coefficient_mass C _
  · exact zero_le_one

theorem orthogonal [Fintype I] {A B : Finset I} (h : Disjoint A B) :
    matrix C A * (matrix C B)ᵀ = 0 := by
  ext u v
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [transpose_apply,matrix_apply,matrix_apply]
  have ht : (u.1.1.val,u.2) ≠ (v.1.1.val,v.2) := by
    intro he
    have hv : u.1.1.val = v.1.1.val := congrArg Prod.fst he
    exact Finset.disjoint_left.mp h (hv ▸ u.1.1.property) v.1.1.property
  split
  · rename_i hu
    rw [ite_eq_right (show (v.1.1.val,v.2) ≠ k from fun he => ht (hu.trans he.symm)),mul_zero]
  · rw [zero_mul]

variable [Fintype I] (w : I → ℝ)

omit [Fintype I] in
theorem project_eq (u : I × Fin 2) (σ : SpinConfiguration 2) :
    Pulse.White.project (matrix C A) (point C A w) u σ =
      if u.1 ∈ A then signal C w u σ else 0 := by
  rw [Pulse.White.project,transpose_mulVec]
  by_cases h : u.1 ∈ A
  · rw [dite_eq_left h,ite_eq_left h,signal,← Finset.sum_coe_sort (C u.1),mul_sum]
    rfl
  rw [dite_eq_right h,ite_eq_right h]

theorem joined_eq {A B : Finset I} (hs : A ∪ B = univ) (hd : Disjoint A B) :
    signal C w = Pulse.White.joined (matrix C A) (matrix C B) (point C A w) (point C B w) := by
  funext u σ
  rw [Pulse.White.joined, Pi.add_apply, project_eq, project_eq]
  by_cases h : u.1 ∈ A
  · rw [ite_eq_left h, ite_eq_right (disjoint_left.mp hd h), add_zero]
  have hb : u.1 ∈ B := (mem_union.mp (hs.symm ▸ mem_univ u.1)).resolve_left h
  rw [ite_eq_right h, ite_eq_left hb, zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
