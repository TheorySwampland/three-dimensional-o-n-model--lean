module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Functional

/-!
# Transfer from projected probes to arbitrary internal scalars

Covariance determines the matrix value on a projected probe. Testing this
identity against all symmetric tensors reduces equality of functionals to
agreement on observables fixed by one matrix-element projector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

theorem contraction_comm (A B : Tensor) : contraction A B = contraction B A := by
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem contraction_sum {ι : Type} (A : Tensor) (F : ι → Tensor) (s : Finset ι) :
    contraction A (∑ i ∈ s, F i) = ∑ i ∈ s, contraction A (F i) := by
  simp only [contraction, Matrix.sum_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace IsTensorDual

variable {L : Observable → Tensor} {U X : Observable} {c : Part}

private theorem map_projectAlong_eq (h : IsTensorDual c U L) (hX : IsScalarProbe X)
    (A : Tensor) :
    L (projectAlong c A X) = projectCoefficient c •
      ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose) •
          (cubeMatrix π s * L X * (cubeMatrix π s).transpose) := by
  let F (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Observable :=
    contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose) •
      (fun σ => X (σ ∘ signedPermutation π (direction ∘ s)))
  have hf (π s) : IsScalarProbe (F π s) := (hX.rotate π s).smul _
  have hf' (π) : IsScalarProbe (∑ s, F π s) := .sum _ (hf π) _
  have he : projectAlong c A X = projectCoefficient c • ∑ π, ∑ s, F π s := by
    funext σ
    simp only [projectAlong_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F]
  rw [he, h.map_smul (.sum _ hf' _), h.map_sum _ hf']
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [h.map_sum _ (hf π)]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [F]
  rw [h.map_smul (hX.rotate π s), h.rotate hX]

theorem map_projectAlong (h : IsTensorDual c U L) (hX : IsScalarProbe X)
    {A : Tensor} (hA : A.IsSymm) :
    L (projectAlong c A X) =
      (contraction A (L X) / contraction (polarization c) (polarization c)) • polarization c := by
  apply contraction_ext
  intro T
  rw [h.map_projectAlong_eq hX, contraction_smul_right, contraction_smul_right]
  simp only [contraction_sum, contraction_smul_right]
  simp only [contraction_comm T]
  rw [cubic_matrix_element c A (L X) T hA (h.symmetric hX), contraction_tracelessComponent,
    h.component hX]

/-- The reference-direction restriction determines the full functional. -/
theorem ext_on_scalar {L' : Observable → Tensor} (h : IsTensorDual c U L)
    (h' : IsTensorDual c U L') (he : ∀ Y, Admissible c Y → L Y = L' Y)
    (hX : IsScalarProbe X) : L X = L' X := by
  apply contraction_ext_symm (h.symmetric hX) (h'.symmetric hX)
  intro A hA
  have heq := congrArg (contraction (polarization c)) (he _ (hX.projectAlong c A))
  rw [h.map_projectAlong hX hA, h'.map_projectAlong hX hA,
    contraction_smul_right, contraction_smul_right,
    div_mul_cancel₀ _ (polarization_norm_ne_zero c),
    div_mul_cancel₀ _ (polarization_norm_ne_zero c)] at heq
  exact heq

end IsTensorDual
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
