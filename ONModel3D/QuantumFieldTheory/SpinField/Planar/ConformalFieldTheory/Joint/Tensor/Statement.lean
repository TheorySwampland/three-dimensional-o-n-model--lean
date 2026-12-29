module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LocalTensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference

/-! # One matrix-valued observable for the calibrated stress readings

The six pairs at the two base widths form a symmetric traceless matrix.
Each cubic component is divided by its limiting constant. Contraction
with any polarization gives the reading used in the lattice limits,
at every spacing and at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Splitting (symmetricPart symmetricPart_symm)
open QFTInfra.Lattice.MaximalCorrelation (translate)

/-- The fixed six-pair matrix with one constant for each cubic type. -/
def localTensor (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (u : Part → ℝ) : LocalTensor := fun σ =>
  (-(u .diagonal)⁻¹) • component (templateTensor Δ B z (D.base .diagonal) σ) .diagonal +
    (-(u .shear)⁻¹) • component (templateTensor Δ B z (D.base .shear) σ) .shear

theorem contraction_component (A T : Tensor) (c : Part) :
    contraction A (component T c) = contraction (component A c) T := by
  cases c <;>
    simp [contraction, component, Fin.sum_univ_three, Matrix.diagonal_apply]

theorem contraction_symmetricPart (A T : Tensor) (hT : T.IsSymm) :
    contraction (symmetricPart A) T = contraction A T := by
  simp only [contraction, symmetricPart, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hT.apply 0 1, hT.apply 0 2,
    hT.apply 1 2]
  ring

theorem contraction_combination (A T V : Tensor) (a b : ℝ) :
    contraction A (a • T + b • V) = a * contraction A T + b * contraction A V := by
  simp only [contraction, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem part_symm {A : Tensor} (h : A.IsSymm) (c : Part) : (component A c).IsSymm := by
  cases c with
  | diagonal => exact Matrix.isSymm_diagonal _
  | shear => exact h.sub (Matrix.isSymm_diagonal _)

variable (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (u : Part → ℝ)

theorem localTensor_symm (σ : SpinConfiguration 2) : (localTensor Δ B z D u σ).IsSymm :=
  ((part_symm (templateTensor_symmetric Δ B z _ σ) _).smul _).add
    ((part_symm (templateTensor_symmetric Δ B z _ σ) _).smul _)

theorem localTensor_trace (σ : SpinConfiguration 2) : (localTensor Δ B z D u σ).trace = 0 := by
  have h (R : ℕ+) (c : Part) : (component (templateTensor Δ B z R σ) c).trace = 0 := by
    have ht := templateTensor_traceless Δ B z R σ
    cases c with
    | diagonal => rw [component, Matrix.trace_diagonal]; exact ht
    | shear => rw [component, Matrix.trace_sub, Matrix.trace_diagonal, ht, zero_sub, neg_eq_zero]
               exact ht
  rw [localTensor, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h, h, smul_zero,
    smul_zero, add_zero]

/-- Every polarization reads the calibrated observable at the base widths,
evaluated on its symmetric part. -/
theorem tensorValue_eq (a : Spacing) (k : ℕ) (A : Tensor) (p : Site)
    (σ : SpinConfiguration 2) :
    tensorValue (localTensor Δ B z D u) a A p σ =
      readTensor Δ B z (constantNormalization D u) a k (symmetricPart A)
        (fun _ => .reference) (translate p σ) := by
  change a.val⁻¹ ^ 3 * contraction A (localTensor Δ B z D u (translate p σ)) = _
  rw [← contraction_symmetricPart _ _ (localTensor_symm Δ B z D u _), localTensor,
    contraction_combination, contraction_component, contraction_component]
  have h (c : Part) := template_eq_contraction Δ B z (D.base c) (component (symmetricPart A) c)
    (part_symm (symmetricPart_symm A) c)
  simp only [readTensor, readPart, constantNormalization, multiplier, h, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- For a symmetric polarization no projection is needed. -/
theorem tensorValue_of_symm (a : Spacing) (k : ℕ) {A : Tensor} (hA : A.IsSymm) (p : Site)
    (σ : SpinConfiguration 2) :
    tensorValue (localTensor Δ B z D u) a A p σ =
      readTensor Δ B z (constantNormalization D u) a k A (fun _ => .reference)
        (translate p σ) := by
  have he : symmetricPart A = A := by
    rw [symmetricPart, hA.eq, ← two_smul ℝ, smul_smul]
    norm_num
  rw [tensorValue_eq Δ B z D u a k, he]

/-- The same statement at the origin as an identity of observables. -/
theorem tensorValue_zero (a : Spacing) (k : ℕ) {A : Tensor} (hA : A.IsSymm) :
    (fun σ => tensorValue (localTensor Δ B z D u) a A 0 σ) =
      readTensor Δ B z (constantNormalization D u) a k A (fun _ => .reference) := by
  funext σ
  rw [tensorValue_of_symm Δ B z D u a k hA]
  congr 1
  funext x
  exact congrArg σ (zero_add x)

/-- The symmetric part with its trace removed. -/
def reduced (A : Tensor) : Tensor := symmetricPart A - (A.trace / 3) • (1 : Tensor)

theorem reduced_symm (A : Tensor) : (reduced A).IsSymm :=
  (symmetricPart_symm A).sub (Matrix.isSymm_one.smul _)

theorem reduced_trace (A : Tensor) : (reduced A).trace = 0 := by
  simp [reduced, symmetricPart, Matrix.trace_fin_three]
  ring

/-- Only the symmetric traceless part of a polarization is visible. -/
theorem tensorValue_reduced (a : Spacing) (A : Tensor) (p : Site) (σ : SpinConfiguration 2) :
    tensorValue (localTensor Δ B z D u) a (reduced A) p σ =
      tensorValue (localTensor Δ B z D u) a A p σ := by
  change a.val⁻¹ ^ 3 * contraction (reduced A) (localTensor Δ B z D u (translate p σ)) =
    a.val⁻¹ ^ 3 * contraction A (localTensor Δ B z D u (translate p σ))
  rw [← contraction_symmetricPart A _ (localTensor_symm Δ B z D u _)]
  have ht := localTensor_trace Δ B z D u (translate p σ)
  rw [Matrix.trace_fin_three] at ht
  congr 1
  simp only [contraction, reduced, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide),
    Matrix.one_apply_ne (show (0 : Fin 3) ≠ 2 by decide),
    Matrix.one_apply_ne (show (1 : Fin 3) ≠ 0 by decide),
    Matrix.one_apply_ne (show (1 : Fin 3) ≠ 2 by decide),
    Matrix.one_apply_ne (show (2 : Fin 3) ≠ 0 by decide),
    Matrix.one_apply_ne (show (2 : Fin 3) ≠ 1 by decide)]
  linear_combination (-(A.trace / 3)) * ht

/-- The two spin labels and the tensor are the reference slots. -/
theorem stressObservable_eq (a : Spacing) (k : ℕ) (l : Fin 2 ⊕ Frame 2) (p : Site)
    (σ : SpinConfiguration 2) :
    stressObservable z (localTensor Δ B z D u) a l p σ =
      reading Δ B z (constantNormalization D u) a k (referenceSlot l) (translate p σ) := by
  cases l with
  | inl i =>
    change spinValue z a (Pi.single i 1) p σ = (z a).val * (σ (p + 0)).val i
    simp [spinValue, Pi.single_apply]
  | inr A => exact tensorValue_eq Δ B z D u a k A p σ

/-- Joint words of spins and tensors are the words of the lattice limits. -/
theorem latticeCorrelation_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (k : ℕ) {n : ℕ} (l : Fin n → Fin 2 ⊕ Frame 2) :
    latticeCorrelation ν (stressObservable z (localTensor Δ B z D u)) a l =
      word ν Δ B z (constantNormalization D u) a k (referenceSlot ∘ l) := by
  funext p
  simp only [latticeCorrelation, word, stressObservable_eq Δ B z D u a k, Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
