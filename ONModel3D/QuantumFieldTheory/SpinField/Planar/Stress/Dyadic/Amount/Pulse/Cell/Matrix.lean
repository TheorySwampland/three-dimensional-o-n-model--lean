module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.White

/-! A white coordinate records one spin component in one sensor cell.
The recombination matrix has disjoint columns and is contractive.
Restricting to disjoint sensor families gives orthogonal row spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell


open Matrix Height.Distance

variable {I : Type} (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A : Finset I)

/-- A physical spin can occur twice, once in each colour. The row
records which report is being sampled. -/
abbrev Row := Σ i : ↥A, ↥(sites N r ω (j i.val))

def site (k : Row N r ω j A) : Site := k.2.val

open scoped Classical in
def matrix : Matrix (Row N r ω j A × Fin 2) (I × Fin 2) ℝ :=
  Matrix.of fun k u =>
    if (k.1.1.val,k.2) = u then phi N ω (j k.1.1.val) k.1.2.val else 0

open scoped Classical in
theorem matrix_apply (k : Row N r ω j A × Fin 2) (u : I × Fin 2) :
    matrix N r ω j A k u =
      if (k.1.1.val,k.2) = u then phi N ω (j k.1.1.val) k.1.2.val else 0 := rfl

open scoped Classical in
theorem transpose_mulVec (F : Row N r ω j A × Fin 2 → ℝ) (u : I × Fin 2) :
    ((matrix N r ω j A)ᵀ *ᵥ F) u =
      if h : u.1 ∈ A then
        ∑ x : ↥(sites N r ω (j u.1)), phi N ω (j u.1) x.val * F (⟨⟨u.1,h⟩,x⟩,u.2)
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
    ((matrix N r ω j A)ᵀ * matrix N r ω j A) u v = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [transpose_apply,matrix_apply,matrix_apply]
  split
  · rename_i hu
    rw [ite_eq_right (show (k.1.1.val,k.2) ≠ v from fun h => hne (hu.symm.trans h)),mul_zero]
  · rw [zero_mul]

open scoped Classical in
theorem diagonal_eq (u : I × Fin 2) :
    ((matrix N r ω j A)ᵀ * matrix N r ω j A) u u =
      if u.1 ∈ A then ∑ z ∈ sites N r ω (j u.1), phi N ω (j u.1) z ^ 2 else 0 := by
  change ((matrix N r ω j A)ᵀ *ᵥ (fun k => matrix N r ω j A k u)) u = _
  rw [transpose_mulVec]
  by_cases hu : u.1 ∈ A
  · rw [dite_eq_left hu,ite_eq_left hu,← Finset.sum_coe_sort (sites N r ω (j u.1))]
    simp only [matrix_apply,Prod.mk.eta,ite_true,sq]
  rw [dite_eq_right hu,ite_eq_right hu]

theorem diagonal_le (u : I × Fin 2) :
    ((matrix N r ω j A)ᵀ * matrix N r ω j A) u u ≤ 1 := by
  rw [diagonal_eq]
  split
  · exact sum_sq_le _ _ _ _
  · exact zero_le_one

theorem orthogonal [Fintype I] {A B : Finset I} (h : Disjoint A B) :
    matrix N r ω j A * (matrix N r ω j B)ᵀ = 0 := by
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

variable (ν : Grid.Law) (b : Bool) (x : Profile)

def amp (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (x : Profile) (k : Row N r ω j A) : ℝ :=
  Real.sqrt (Block.precision N ν ω b x (j k.1.val))

def white (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (x : Profile)
    (k : Row N r ω j A × Fin 2) (σ : SpinConfiguration 2) : ℝ :=
  amp N ν r ω b j A x k.1 * (σ (site N r ω j A k.1)).val k.2

theorem project (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (x : Profile)
    (hwidth : ∀ i ∈ A, 4 * (N.k : ℝ)^2 ≤ N.length (j i).1)
    (hx : ∀ i ∈ A, 0 ≤ N.varying ω b x (j i)) :
    White.project (matrix N r ω j A) (white N ν r ω b j A x) =
      Block.kept N (Grid.Window.standard N.k N.hk) ν r ω b j A x := by
  classical
  funext u σ
  rw [White.project,transpose_mulVec,Block.kept]
  by_cases h : u.1 ∈ A
  · rw [dite_eq_left h,ite_eq_left h,channel ν r ω (j u.1) (hwidth _ h) (hx _ h),
      ← Finset.sum_coe_sort (sites N r ω (j u.1))]
    rfl
  rw [dite_eq_right h,ite_eq_right h]
  rfl

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
