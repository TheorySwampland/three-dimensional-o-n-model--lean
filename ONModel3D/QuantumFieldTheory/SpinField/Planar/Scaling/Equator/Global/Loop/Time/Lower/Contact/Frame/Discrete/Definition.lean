module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Separation

/-! Atom labels and almost-everywhere hypotheses for the four-coordinate table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory
open Recovery.Plane.Arm.Product (combine)
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

abbrev Atom (P : Fin 4 → Measure X) (ℓ : Fin 4 → X → ℕ) (i : Fin 4) :=
  {n : ℕ // 0 < P i {x | ℓ i x = n}}

def discrete {P : Fin 4 → Measure X} {ℓ : Fin 4 → X → ℕ} (t : Table)
    (a : Atom P ℓ 0) (b : Atom P ℓ 1) (c : Atom P ℓ 2) (d : Atom P ℓ 3) : Prop :=
  t ![a.val,b.val,c.val,d.val] = true

def Rows (P : Fin 4 → Measure X) (I : Set (Fin 4)) : Measure (I → X) :=
  Measure.pi (fun i : I => P i.val)

def fiber (S : Set (Fin 4 → X)) (I : Set (Fin 4)) (b : ↥(Iᶜ) → X) : Set (I → X) :=
  {a | combine I a b ∈ S}

def SliceAgreement (P : Fin 4 → Measure X) (S : Set (Fin 4 → X)) (I : Set (Fin 4)) : Prop :=
  ∃ good : Set (↥(Iᶜ) → X), (∀ᵐ b ∂Rows P Iᶜ, b ∈ good) ∧
    ∀ b ∈ good, ∀ b' ∈ good,
      (∀ᵐ a ∂Rows P I, a ∈ fiber S I b ↔ a ∈ fiber S I b') ∨
      (∀ᵐ a ∂Rows P I, ¬ (a ∈ fiber S I b ∧ a ∈ fiber S I b'))

def SingletonAtoms (P : Fin 4 → Measure X) (ℓ : Fin 4 → X → ℕ)
    (S : Set (Fin 4 → X)) (i : Fin 4) : Prop :=
  ∀ᵐ b ∂Rows P ({i} : Set (Fin 4))ᶜ, ∃ n : ℕ,
    ∀ᵐ a ∂Rows P {i}, a ∈ fiber S {i} b ↔ ℓ i (a ⟨i,by simp⟩) = n

def PositiveFibers (P : Fin 4 → Measure X) (S : Set (Fin 4 → X)) (i : Fin 4) : Prop :=
  ∀ᵐ b ∂Rows P ({i} : Set (Fin 4))ᶜ, 0 < Rows P {i} (fiber S {i} b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
