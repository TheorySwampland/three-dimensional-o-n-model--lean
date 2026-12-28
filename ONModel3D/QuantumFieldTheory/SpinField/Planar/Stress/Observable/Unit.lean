module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Dual

/-!
# Reading a calibrated matrix on tensor probes

For any covariant family the diagonal and shear coefficients are read separately.
On the corresponding reference width each scalar coefficient is exactly one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction MeasureTheory Filter
open scoped Topology

theorem contraction_smul_right (A T : Tensor) (a : ℝ) :
    contraction A (a • T) = a * contraction A T := by
  simp only [contraction, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]

theorem polarization_norm_ne_zero (c : Part) :
    contraction (polarization c) (polarization c) ≠ 0 := by
  rw [polarization_norm]
  cases c <;> norm_num

theorem tracelessComponent_polarization_cross {c d : Part} (h : c ≠ d) :
    tracelessComponent (polarization d) c = 0 := by
  cases c <;> cases d <;> try exact (h rfl).elim
  all_goals
    simp only [tracelessComponent, polarization_trace, zero_div, zero_smul, sub_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [component, polarization]

theorem projectAlong_smul (c : Part) (A : Tensor) (a : ℝ) (X : Observable) :
    projectAlong c A (a • X) = a • projectAlong c A X := by
  simpa only [zero_smul, add_zero] using projectAlong_combination c A X X a 0

theorem Admissible.projectAlong_self {c : Part} {X : Observable} (hX : Admissible c X)
    {A : Tensor} (hA : A.IsSymm) :
    projectAlong c A X =
      (contraction A (polarization c) / contraction (polarization c) (polarization c)) • X := by
  rw [← hX.2.2.2.2, project_eq_cubicAverage, projectAlong_smul,
    (cubicAverage_covariant (polarization c) X).projectAlong c hA (polarization_symm c),
    contraction_tracelessComponent, tracelessComponent_polarization, smul_comm]

theorem Admissible.projectAlong_cross {c d : Part} {X : Observable} (hX : Admissible d X)
    (hd : c ≠ d) {A : Tensor} (hA : A.IsSymm) : projectAlong c A X = 0 := by
  rw [← hX.2.2.2.2, project_eq_cubicAverage, projectAlong_smul,
    (cubicAverage_covariant (polarization d) X).projectAlong c hA (polarization_symm d),
    contraction_tracelessComponent, tracelessComponent_polarization_cross hd]
  simp [contraction]

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration} {X : Observable} {c d : Part}

/-- A probe fixed by a cubic projector gives exactly the corresponding matrix unit. -/
theorem dualTensor_admissible (h : Calibrated ν Δ B z D) (hX : Admissible c X) :
    dualTensor D c X = D.coefficient c X • polarization c := by
  apply contraction_ext_symm (dualTensor_symmetric _ _ _) ((polarization_symm c).smul _)
  intro A hA
  rw [h.contraction_dualTensor c hX.scalar, hX.projectAlong_self hA,
    h.coefficient_smul hX, contraction_smul_right, ← mul_assoc,
    mul_div_cancel₀ _ (polarization_norm_ne_zero c), mul_comm]

theorem dualTensor_cross (h : Calibrated ν Δ B z D) (hX : Admissible d X) (hd : c ≠ d) :
    dualTensor D c X = 0 := by
  apply contraction_ext_symm (dualTensor_symmetric _ _ _) Matrix.isSymm_zero
  intro A hA
  have hzero : D.coefficient c 0 = 0 := by
    simpa only [zero_smul, zero_mul] using h.coefficient_smul (hX.scalar.project c) 0
  rw [h.contraction_dualTensor c hX.scalar, hX.projectAlong_cross hd hA, hzero]
  simp [contraction]

theorem dualTensor_contraction (h : Calibrated ν Δ B z D) (c : Part)
    {T : SpinConfiguration 2 → Tensor} (hT : CubicTensor T)
    (hprobe : ∀ A : Tensor, A.IsSymm → IsScalarProbe (fun σ => contraction A (T σ)))
    {M : Tensor} (hM : M.IsSymm) :
    dualTensor D c (fun σ => contraction M (T σ)) =
      D.coefficient c (fun σ => contraction (polarization c) (T σ)) • tracelessComponent M c := by
  have hP : Admissible c (fun σ => contraction (polarization c) (T σ)) := by
    simpa only [hT.project] using (hprobe _ (polarization_symm c)).project c
  apply contraction_ext_symm (dualTensor_symmetric _ _ _) ((tracelessComponent_symm hM c).smul _)
  intro A hA
  rw [h.contraction_dualTensor c (hprobe M hM), hT.projectAlong c hA hM,
    h.coefficient_smul hP, contraction_smul_right, ← mul_assoc,
    mul_div_cancel₀ _ (polarization_norm_ne_zero c), mul_comm, contraction_tracelessComponent]

theorem dualTensor_template (h : Calibrated ν Δ B z D) (c : Part) (R : ℕ+)
    {A : Tensor} (hA : A.IsSymm) :
    dualTensor D c (template Δ B z R A) =
      D.coefficient c (template Δ B z R (polarization c)) • tracelessComponent A c := by
  rw [template_eq_contraction Δ B z R A hA,
    template_eq_contraction Δ B z R _ (polarization_symm c)]
  apply h.dualTensor_contraction c (templateTensor_cubic _ _ _ _) _ hA
  intro M hM
  rw [← template_eq_contraction Δ B z R M hM]
  exact template_scalar _ _ _ _ _

/-- The fixed reference at its chosen width has the identity matrix coefficient
on its own traceless cubic subspace. -/
theorem dualTensor_reference (h : Calibrated ν Δ B z D) (c : Part)
    {A : Tensor} (hA : A.IsSymm) :
    dualTensor D c (template Δ B z (D.base c) A) = tracelessComponent A c := by
  rw [h.dualTensor_template c _ hA]
  obtain ⟨_, _, hc⟩ := h
  rw [(hc c).2.2.2.1, one_smul]

end Calibrated
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
