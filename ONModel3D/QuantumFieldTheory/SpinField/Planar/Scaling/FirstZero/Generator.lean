module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate

/-! Exponential and finite-product generators of a pair of magnetic
sources. The auxiliary variable is the common field amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision MeasureTheory
open scoped ComplexConjugate

def Valid (A : Source) : Prop := ∀ i, Window (A i)

abbrev Label := {f : RealTest // Window f}

def table (μ : FieldLaw 2) : Stable.Data Label :=
  fun p n => moment μ (p.map Subtype.val) (n.map Subtype.val)

structure RegularLaw (μ : FieldLaw 2) : Prop where
  products : HasProducts μ
  stable : Stable.Result (table μ)

def amplitude (A : Source) (ω : Field 2) : ℂ :=
  magnetic ω (A 0) + conj (magnetic ω (A 1))

def generator (μ : FieldLaw 2) (A : Source) (t : ℂ) : ℂ :=
  ∫ ω, Complex.exp (t * amplitude A ω) ∂μ.toMeasure

def finite (μ : FieldLaw 2) (A : Source) (k : ℕ) (t : ℂ) : ℂ :=
  ∫ ω, (1 + t / k * magnetic ω (A 0)) ^ k *
    (1 + t / k * conj (magnetic ω (A 1))) ^ k ∂μ.toMeasure

def coefficient (μ : FieldLaw 2) (A : Source) (k : ℕ) : ℂ :=
  moment μ (List.replicate k (A 0)) (List.replicate k (A 1)) / (k.factorial : ℂ) ^ 2

theorem sourceValue_eq (μ : FieldLaw 2) (A : Source) (u : ℝ) :
    sourceValue μ A u = generator μ A (Complex.I / Real.sqrt u) := rfl

@[simp] theorem generator_zero (μ : FieldLaw 2) (A : Source) : generator μ A 0 = 1 := by
  simp [generator]

theorem SupportedIn.valid {D} {A : Source} (h : SupportedIn D A) : Valid A :=
  fun i => ⟨(h i).2.1, (h i).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
