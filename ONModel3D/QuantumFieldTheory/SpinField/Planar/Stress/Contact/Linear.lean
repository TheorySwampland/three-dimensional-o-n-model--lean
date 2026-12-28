module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound

/-! An arbitrary tensor test is a finite combination of fixed polarizations.
The lattice formula and the continuum kernel use the same matrix pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- Linearity in the input polarization, with the scale held fixed at 1/R. -/
theorem template_linear (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) :
    IsLinearMap ℝ (template Δ B z R) := by
  constructor
  · intro A E
    funext σ
    simp only [template, stress, weight_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      mul_add]
  · intro u A
    funext σ
    simp only [template, stress, weight_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    ring

theorem component_linear (c : Part) :
    IsLinearMap ℝ (fun A => component A c) := by
  constructor
  · intro A E
    have he : Matrix.diagonal (A + E).diag =
        Matrix.diagonal A.diag + Matrix.diagonal E.diag := by
      rw [Matrix.diag_add, Matrix.diagonal_add]
      rfl
    cases c with
    | diagonal => exact he
    | shear =>
      simp only [component, he]
      abel
  · intro u A
    cases c <;> simp only [component, Matrix.diag_smul, Matrix.diagonal_smul, smul_sub]

theorem readPart_linear (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (b : Spacing) (k : ℕ) (c : Part) (w : Width) :
    IsLinearMap ℝ (fun A => readPart Δ B z D b k A c w) := by
  have ht (R : ℕ+) := template_linear Δ B z R
  have hu := component_linear c
  constructor
  · intro A E
    cases w <;> simp only [readPart, hu.map_add, (ht _).map_add, smul_add]
  · intro r A
    cases w <;> simp only [readPart, hu.map_smul, (ht _).map_smul]
    all_goals simp only [smul_comm _ r]

/-- Tensor contraction as a linear map into lattice observables. -/
def readTensorLinear (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (b : Spacing) (k : ℕ) (W : Part → Width) : Tensor →ₗ[ℝ] Observable :=
  let p (c : Part) := (readPart_linear Δ B z D b k c (W c)).mk' _
  p .diagonal + p .shear

theorem readTensor_pair (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (b : Spacing) (k : ℕ) (W : Part → Width) (A : Tensor) (hA : A.IsSymm) :
    readTensor Δ B z D b k A W = ∑ t : Fin 3 × Fin 3,
      (A t.1 t.2 / 2) • readTensor Δ B z D b k (Insertion.pair t) W := by
  let L := readTensorLinear Δ B z D b k W
  change L A = ∑ t : Fin 3 × Fin 3, (A t.1 t.2 / 2) • L (Insertion.pair t)
  calc
    L A = L (∑ t : Fin 3 × Fin 3, (A t.1 t.2 / 2) • Insertion.pair t) :=
      congrArg L (Insertion.sum_pair A hA).symm
    _ = _ := by simp only [map_sum, map_smul]

namespace ContactGrid

variable {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}

theorem kernel_linear (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    {y : Config 2 (n + 1)} (hy : Function.Injective y) :
    IsLinearMap ℝ (fun A => G (n + 1) (Fin.cons (.inr A) (.inl ∘ l)) y) := by
  have h := (hg _ (Fin.cons (.inr 0) (.inl ∘ l)) y hy 0).1
  simpa only [Function.update_eq_self, Fin.update_cons_zero] using h

theorem kernel_pair (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    {y : Config 2 (n + 1)} (hy : Function.Injective y) (A : Tensor) (hA : A.IsSymm) :
    G (n + 1) (Fin.cons (.inr A) (.inl ∘ l)) y =
      ∑ t : Fin 3 × Fin 3, (A t.1 t.2 / 2) *
        G (n + 1) (Fin.cons (.inr (Insertion.pair t)) (.inl ∘ l)) y := by
  let L := (kernel_linear hg l hy).mk' _
  change L A = ∑ t : Fin 3 × Fin 3, (A t.1 t.2 / 2) • L (Insertion.pair t)
  calc
    L A = L (∑ t : Fin 3 × Fin 3, (A t.1 t.2 / 2) • Insertion.pair t) :=
      congrArg L (Insertion.sum_pair A hA).symm
    _ = _ := by simp only [map_sum, map_smul]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
