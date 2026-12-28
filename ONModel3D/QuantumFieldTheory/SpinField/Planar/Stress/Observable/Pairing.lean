module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Orthogonality of the two cubic matrix elements

The fixed diagonal and shear polarizations have squared norms `2` and `1/2`.
The projection in a general direction divides the pairing in that cubic
component by the squared norm of its own reference polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

/-- The two parts of a symmetric tensor after discarding its trace. -/
def tracelessComponent (A : Tensor) : Part → Tensor
  | .diagonal => component A .diagonal - (A.trace / 3) • (1 : Tensor)
  | .shear => component A .shear

theorem tracelessComponent_sum (A : Tensor) :
    tracelessComponent A .diagonal + tracelessComponent A .shear =
      A - (A.trace / 3) • (1 : Tensor) := by
  simp only [tracelessComponent, component]
  abel

theorem tracelessComponent_trace (A : Tensor) (c : Part) :
    (tracelessComponent A c).trace = 0 := by
  cases c <;> simp [tracelessComponent, component, Matrix.trace, Fin.sum_univ_three]
  ring

theorem tracelessComponent_symm {A : Tensor} (hA : A.IsSymm) (c : Part) :
    (tracelessComponent A c).IsSymm := by
  cases c with
  | diagonal => exact (Matrix.isSymm_diagonal _).sub (Matrix.isSymm_one.smul _)
  | shear => exact hA.sub (Matrix.isSymm_diagonal _)

theorem tracelessComponent_polarization (c : Part) :
    tracelessComponent (polarization c) c = polarization c := by
  cases c <;> simp only [tracelessComponent, polarization_trace, zero_div, zero_smul, sub_zero]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [component, polarization]

/-- Matrix-element orthogonality for a signed permutation of a symmetric pair. -/
theorem cubic_matrix_element (c : Part) (A B T : Tensor) (hA : A.IsSymm) (hB : B.IsSymm) :
    projectCoefficient c * (∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
      contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose) *
        contraction (cubeMatrix π s * B * (cubeMatrix π s).transpose) T) =
    contraction (tracelessComponent A c) B / contraction (polarization c) (polarization c) *
      contraction (polarization c) T := by
  cases c with
  | diagonal =>
    simp only [CubicAverage.diagonal_sign_sum]
    simp only [sum_perm_three, projectCoefficient,
      polarization_norm, contraction_diagonal_polarization]
    norm_num [tracelessComponent, component, contraction, Fin.sum_univ_three, Matrix.trace_fin_three,
      Equiv.swap_apply_def]
    ring
  | shear =>
    simp only [fun π => CubicAverage.shear_sign_sum π A B T hA hB]
    simp only [sum_perm_three, projectCoefficient, polarization_norm, contraction_shear_polarization]
    norm_num [tracelessComponent, component, contraction, Fin.sum_univ_three,
      Equiv.swap_apply_def]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
