module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Unit

/-! # The two channels read back from the projected tensor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

private theorem cross {c d : Part} (h : c ≠ d)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    contraction (polarization c)
      (cubeMatrix π s * polarization d * (cubeMatrix π s).transpose) = 0 := by
  have hd (i : Fin 3) : polarization .shear i i = 0 := by
    fin_cases i <;> norm_num [polarization]
  have hs (i j : Fin 3) (hne : i ≠ j) : polarization .diagonal i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | norm_num [polarization]
  cases c <;> cases d
  · exact (h rfl).elim
  · simp only [contraction_diagonal_polarization, cubeMatrix_conjugate, hd, mul_zero, sub_zero]
  · have hn := π.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    simp only [contraction_shear_polarization, cubeMatrix_conjugate, hs _ _ hn, hs _ _ hn.symm,
      mul_zero, add_zero, zero_div]
  · exact (h rfl).elim

private theorem lift_cross {c d : Part} (h : c ≠ d) (X : Observable) (σ : SpinConfiguration 2) :
    contraction (polarization c) (lift d X σ) = 0 := by
  simp only [lift, contraction_smul_right, contraction_cubicAverage, cross h, zero_mul,
    Finset.sum_const_zero, mul_zero]

private theorem lift_same (c : Part) (X : Observable) (σ : SpinConfiguration 2) :
    contraction (polarization c) (lift c X σ) = project c (internalAverage X) σ := by
  rw [lift, contraction_smul_right, project_eq_cubicAverage]
  rfl

theorem tensor_contraction (X : Part → Observable) (c : Part) :
    (fun σ => contraction (polarization c) (tensor X σ)) = project c (internalAverage (X c)) := by
  have ha (A L R : Tensor) : contraction A (L + R) = contraction A L + contraction A R := by
    simp only [contraction, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  funext σ
  rw [tensor, ha]
  cases c with
  | diagonal =>
    rw [lift_same, lift_cross (show Part.diagonal ≠ Part.shear by intro h; cases h), add_zero]
  | shear =>
    rw [lift_same, lift_cross (show Part.shear ≠ Part.diagonal by intro h; cases h), zero_add]

variable {ν : Law} {r : ℕ} {a B D K ℓ M : ℝ} {P : Plan}

theorem Plan.Valid.admissible (h : P.Valid ν M a B D r)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (c : Part) : Admissible c (fun σ => contraction (polarization c) (P.value ν ℓ M K σ)) := by
  have hX := h.controlled ha hB hM hK hℓ c
  have hu : IsCylinderProbe (P.scalars ν ℓ M K c) := ⟨hX.bounded, r, hX.support⟩
  rw [Plan.value, tensor_contraction]
  exact hu.internalAverage.project c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
