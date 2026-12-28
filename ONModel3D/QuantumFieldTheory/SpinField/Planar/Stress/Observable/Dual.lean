module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Read
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# Matrix coefficient of a local scalar probe

Each Cartesian entry is obtained from the measured scalar coefficient after a
matrix-element projection. The squared reference norm compensates for the
nonunit polarizations in the two cubic types. These are the finite-dimensional
and ratio-limit statements of equation (6) of the stress duality argument.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction MeasureTheory Filter
open scoped Topology

/-- The signed matrix coefficient in the calibrated unit. -/
def dualTensor (D : Calibration) (c : Part) (X : Observable) : Tensor :=
  Matrix.of fun i j => contraction (polarization c) (polarization c) *
    D.coefficient c (projectAlong c (Matrix.single i j 1) X)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration} {X Y : Observable} {c : Part}

theorem dualTensor_symmetric (D : Calibration) (c : Part) (X : Observable) :
    (dualTensor D c X).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [dualTensor, Matrix.of_apply, ← Matrix.transpose_single i j, projectAlong_transpose]

theorem contraction_single (i j : Fin 3) (T : Tensor) :
    contraction (Matrix.single i j 1) T = T i j := by
  simp [contraction, Matrix.single_apply, ite_and, ite_mul]

theorem contraction_ext {T U : Tensor} (h : ∀ A, contraction A T = contraction A U) :
    T = U := by
  ext i j
  simpa only [contraction_single] using h (Matrix.single i j 1)

theorem contraction_ext_symm {T U : Tensor} (hT : T.IsSymm) (hU : U.IsSymm)
    (h : ∀ A : Tensor, A.IsSymm → contraction A T = contraction A U) : T = U := by
  ext i j
  let A : Tensor := Matrix.single i j 1 + Matrix.single j i 1
  have hA : A.IsSymm := by
    change A.transpose = A
    simp only [A, Matrix.transpose_add, Matrix.transpose_single, add_comm]
  have hadd (K : Tensor) : contraction A K =
      contraction (Matrix.single i j 1) K + contraction (Matrix.single j i 1) K := by
    simp only [A, contraction, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have he := h _ hA
  rw [hadd, hadd, contraction_single, contraction_single, contraction_single, contraction_single,
    hT.apply i j, hU.apply i j] at he
  linarith

theorem contraction_tracelessComponent (A T : Tensor) (c : Part) :
    contraction (tracelessComponent A c) T = contraction A (tracelessComponent T c) := by
  cases c <;> simp [contraction, tracelessComponent, component, Fin.sum_univ_three,
    Matrix.trace_fin_three]
  ring

namespace Calibrated

theorem dualTensor_linear (h : Calibrated ν Δ B z D) (c : Part)
    (hX : IsScalarProbe X) (hY : IsScalarProbe Y) (a b : ℝ) :
    dualTensor D c (a • X + b • Y) = a • dualTensor D c X + b • dualTensor D c Y := by
  ext i j
  simp only [dualTensor, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, projectAlong_combination, h.coefficient_linear (hX.projectAlong c _)
      (hY.projectAlong c _)]
  ring

/-- A single coefficient recovers every contraction of the same matrix. -/
theorem contraction_dualTensor (h : Calibrated ν Δ B z D) (c : Part)
    (hX : IsScalarProbe X) (A : Tensor) :
    contraction A (dualTensor D c X) = contraction (polarization c) (polarization c) *
      D.coefficient c (projectAlong c A X) := by
  let L : Tensor →ₗ[ℝ] ℝ :=
    { toFun := fun M => contraction (polarization c) (polarization c) *
        D.coefficient c (projectAlong c M X)
      map_add' := by
        intro M N
        rw [projectAlong_add_tensor, h.coefficient_add (hX.projectAlong c M) (hX.projectAlong c N),
          mul_add]
      map_smul' := by
        intro a M
        rw [projectAlong_smul_tensor, h.coefficient_smul (hX.projectAlong c M)]
        exact mul_left_comm _ _ _ }
  change contraction A (dualTensor D c X) = L A
  have hA : A = ∑ i, ∑ j, A i j • (Matrix.single i j 1 : Tensor) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- The entire matrix is measured using the original antipodal pair in its type. -/
theorem tendsto_dualTensor (h : Calibrated ν Δ B z D) (c : Part)
    (hX : IsScalarProbe X) (A : Tensor) :
    Tendsto (fun n => contraction (polarization c) (polarization c) *
      (antipodal ν Δ c (projectAlong c A X) n / D.factor c n)) atTop
      (𝓝 (contraction A (dualTensor D c X))) := by
  rw [h.contraction_dualTensor c hX]
  exact (h.tendsto_ratio (hX.projectAlong c A)).const_mul _

theorem dualTensor_component (h : Calibrated ν Δ B z D) (c : Part)
    (hX : IsScalarProbe X) :
    tracelessComponent (dualTensor D c X) c = dualTensor D c X := by
  apply contraction_ext
  intro A
  rw [← contraction_tracelessComponent, h.contraction_dualTensor c hX,
    h.contraction_dualTensor c hX, projectAlong_tracelessComponent]

theorem dualTensor_trace (h : Calibrated ν Δ B z D) (c : Part) (hX : IsScalarProbe X) :
    (dualTensor D c X).trace = 0 := by
  rw [← h.dualTensor_component c hX, tracelessComponent_trace]

end Calibrated
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
