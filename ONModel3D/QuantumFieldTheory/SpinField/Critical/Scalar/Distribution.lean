module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wightman
public import QFTInfra.WightmanAxiom.LinearGrowth
import OSReconstruction.Wightman.Reconstruction.Core

/-! The scalar Borchers sequence tests are equivalent to finite lists of
one-label tests, with repeated orders allowed. Use the existing sum and
single-entry identities for the scalar Wightman inner product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable (R : WightmanFamily 2)

/-- Each field word has only one possible component assignment. -/
def W : JointDistribution 2 (Fin 1) :=
  fun n _ => ⟨(R.axioms.linear n).mk' _,R.axioms.tempered n⟩

@[simp] theorem W_apply (n : ℕ) (l : Fin n → Fin 1) (f : Test 2 n) : W R n l f = R.W n f := rfl

private theorem list_sum {k : ℕ} (s : Finset (Fin k)) (A : Fin k → BorchersSequence 2) :
    ∃ X : BorchersSequence 2,
      (∀ Y, WightmanInnerProduct 2 R.W X Y =
        ∑ i ∈ s, WightmanInnerProduct 2 R.W (A i) Y) ∧
      ∀ Y, WightmanInnerProduct 2 R.W Y X =
        ∑ i ∈ s, WightmanInnerProduct 2 R.W Y (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,?_⟩ <;> intro Y <;>
      simp [WightmanInnerProduct,SchwartzMap.conjTensorProduct_zero_left,
        SchwartzMap.conjTensorProduct_zero_right,(R.axioms.linear _).map_zero]
  | @insert i s hi ih =>
    obtain ⟨X,hL,hR⟩ := ih
    refine ⟨A i + X,fun Y => ?_,fun Y => ?_⟩
    · rw [WightmanInnerProduct_add_left _ _ R.axioms.linear,hL,Finset.sum_insert hi]
    · rw [WightmanInnerProduct_add_right _ _ R.axioms.linear,hR,Finset.sum_insert hi]

theorem positive : JointPositiveDefinite (W R) := by
  intro k n l f H hH
  let A (i : Fin k) : BorchersSequence 2 := .single (n i) (f i)
  obtain ⟨X,hL,hR⟩ := list_sum R Finset.univ A
  have he : WightmanInnerProduct 2 R.W X X =
      ∑ i, ∑ j, R.W (n i+n j) (H i j) := by
    rw [hL]
    apply Finset.sum_congr rfl
    intro i _
    rw [hR]
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    rw [WightmanInnerProduct_single_single _ _ R.axioms.linear]
    exact congrArg (R.W _) (SchwartzMap.ext fun x => (hH i j x).symm)
  change (∑ i, ∑ j, R.W (n i+n j) (H i j)).im = 0 ∧
    0 ≤ (∑ i, ∑ j, R.W (n i+n j) (H i j)).re
  rw [← he]
  constructor
  · have hi := congrArg Complex.im (WightmanInnerProduct_hermitian_of R.W R.axioms.hermitian X X)
    rw [Complex.conj_im] at hi
    linarith
  · exact R.axioms.positive ⟨X.funcs,X.bound,X.bound_spec⟩
      (fun i j => (X.funcs i).conjTensorProduct (X.funcs j)) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar
end
