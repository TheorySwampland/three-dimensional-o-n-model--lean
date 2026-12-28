module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cross

/-! # Separate continuations of the two diagonal lattice momenta -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

def slit : Set ℂ := {z | 0 < z.re ∧ z.re < 2*Real.pi}

/-- The real variable remains a parameter when extending a single momentum. -/
def Slice (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℝ → ℂ, ContinuousOn (Function.uncurry F) (slit ×ˢ Set.univ) ∧
    (∀ p, DifferentiableOn ℂ (fun z => F z p) slit) ∧
    (∀ x : ℝ, (x : ℂ) ∈ slit → ∀ p, F x p = f x p)

theorem slit_open : IsOpen slit :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
