module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Linear

/-! Time reversal of the physical stencil. At any fixed width, taking
both cubic components at this same integer radius recovers the physical
reading up to one strictly positive scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open ScalarStressKernel
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width ratio)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B r : ℝ} {m n : ℕ}

private def common (R : ℕ+) : Calibration := ⟨fun _ => R, fun _ _ => 1, fun _ _ => 0, 0⟩

private theorem common_read (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (R : ℕ+) (A : Tensor) :
    readTensor Δ B z (common R) a 0 A (fun _ => .reference) =
      ratio Δ z a R • physical Δ B z a R A := by
  simp only [readTensor, readPart, multiplier, common, div_one, ← smul_add]
  rw [← (template_linear _ _ _ _).map_add,
    show Fixed.component A .diagonal + Fixed.component A .shear = A by
      simp only [Fixed.component, add_sub_cancel]]
  exact Shell.Visitor.physical_eq Δ B z a R A

theorem physical_reflect (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (R : ℕ+) (A : Tensor) (σ : SpinConfiguration 2) :
    physical Δ B z a R (Splitting.symmetricPart A) (σ ∘ axisReflection 0 0) =
      physical Δ B z a R (Splitting.symmetricPart
        (Mirror.frame * A * Mirror.frame.transpose)) σ := by
  have he := Mirror.readTensor_reflect Δ B z (common R) a 0 A (fun _ => .reference) σ
  rw [common_read, common_read, Pi.smul_apply, Pi.smul_apply] at he
  exact mul_left_cancel₀ (Shell.Visitor.ratio_pos Δ z a R).ne' he

theorem factor_reflect (z : Spacing → Spacing) (Δ B r : ℝ) (j : ℕ)
    (l : Fin 2 ⊕ Tensor) (x : Site) (σ : SpinConfiguration 2) :
    factor z Δ B r j l x (σ ∘ axisReflection 0 0) =
      factor z Δ B r j (transform Mirror.frame l) (axisReflection 0 0 x) σ := by
  cases l with
  | inl i => rfl
  | inr A =>
    simp only [factor, transform]
    have he : QFTInfra.LatticeMaximalCorrelation.translate x (σ ∘ axisReflection 0 0) =
        (QFTInfra.LatticeMaximalCorrelation.translate (axisReflection 0 0 x) σ) ∘
          axisReflection 0 0 := Mirror.translate_reflect x σ
    rw [he, physical_reflect]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection
end
