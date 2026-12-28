module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit

/-!
# Cubic projection of tensor probes

A contraction of a covariant tensor projects to one reference component.
The coefficient uses the reference norm from the original lattice definition.
In particular the two observable projectors annihilate one another.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction

theorem CubicTensor.projectAlong {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T)
    (c : Part) {A B : Tensor} (hA : A.IsSymm) (hB : B.IsSymm) :
    Fixed.projectAlong c A (fun σ => contraction B (T σ)) =
      (contraction (tracelessComponent A c) B / contraction (polarization c) (polarization c)) •
        (fun σ => contraction (polarization c) (T σ)) := by
  funext σ
  rw [projectAlong_apply, Pi.smul_apply, smul_eq_mul]
  simp only [h.contraction_rotate σ]
  exact cubic_matrix_element c A B (T σ) hA hB

theorem CubicTensor.project_contraction {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T)
    (c : Part) {B : Tensor} (hB : B.IsSymm) :
    Fixed.project c (fun σ => contraction B (T σ)) =
      (contraction (polarization c) B / contraction (polarization c) (polarization c)) •
        (fun σ => contraction (polarization c) (T σ)) := by
  rw [← projectAlong_polarization, h.projectAlong c (polarization_symm c) hB,
    tracelessComponent_polarization]

theorem contraction_polarization_cross {c d : Part} (h : c ≠ d) :
    contraction (polarization c) (polarization d) = 0 := by
  cases c <;> cases d <;> first | exact (h rfl).elim |
    norm_num [contraction, polarization, Fin.sum_univ_three]

theorem project_cross {c d : Part} (h : c ≠ d) (X : Observable) :
    project c (project d X) = 0 := by
  rw [project_eq_cubicAverage d X, project_smul,
    (cubicAverage_covariant (polarization d) X).project_contraction c (polarization_symm d),
    contraction_polarization_cross h, zero_div, zero_smul, smul_zero]

theorem Admissible.project_cross {c d : Part} {X : Observable}
    (hX : Admissible d X) (h : c ≠ d) : project c X = 0 := by
  conv_lhs => rw [← hX.2.2.2.2]
  exact Fixed.project_cross h X

theorem Admissible.eq_zero_of_distinct {c d : Part} {X : Observable}
    (hc : Admissible c X) (hd : Admissible d X) (h : c ≠ d) : X = 0 :=
  hc.2.2.2.2.symm.trans (hd.project_cross h)

/-- An arbitrary direction of the six-pair template projects to the
reference direction at exactly the same width and magnetic unit. -/
theorem projectAlong_template (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (c : Part)
    {A D : Tensor} (hA : A.IsSymm) (hD : D.IsSymm) :
    projectAlong c A (template Δ B z R D) =
      (contraction (tracelessComponent A c) D / contraction (polarization c) (polarization c)) •
        template Δ B z R (polarization c) := by
  rw [template_eq_contraction Δ B z R D hD,
    template_eq_contraction Δ B z R _ (polarization_symm c)]
  exact (templateTensor_cubic Δ B z R).projectAlong c hA hD

theorem project_template_contraction (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (c : Part)
    {D : Tensor} (hD : D.IsSymm) :
    project c (template Δ B z R D) =
      (contraction (polarization c) D / contraction (polarization c) (polarization c)) •
        template Δ B z R (polarization c) := by
  rw [← projectAlong_polarization, projectAlong_template Δ B z R c (polarization_symm c) hD,
    tracelessComponent_polarization]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
