module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Derivative

/-! Order and visibility at a positive first parameter are properties
of the reference law alone. All positive insertions stay inside the
open region of the lattice test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

def Inside (D : Set (Point 2)) (f : RealTest) : Prop := Window f ∧ tsupport ⇑f ⊆ D

def Minimum (μ : FieldLaw 2) (D : Set (Point 2)) (A : Source) : Prop :=
  ∀ f : RealTest, Inside D f →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), multiplicity μ A ≤ multiplicity μ (vary A f t)

def Visible (μ : FieldLaw 2) (A : Source) (x : Point 2) : Prop :=
  ∃ (f : ℕ → RealTest) (c : ℝ), Concentrates f x ∧ 0 < c ∧
    ∀ n, c ≤ ‖response μ A (f n) (position μ A)‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
end
