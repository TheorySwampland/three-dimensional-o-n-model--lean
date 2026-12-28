module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

/-! Algebraic tensor-slot conditions before the divergence identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

/-- Every stress slot on distinct configurations is linear and symmetric
in its matrix argument and vanishes on the identity. -/
def IsPolarized (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n), Function.Injective x →
    ∀ i : Fin n,
      let insert := fun (A : Tensor) (y : Point 2) =>
        G n (Function.update l i (.inr A)) (Function.update x i y)
      IsLinearMap ℝ (fun A => insert A (x i)) ∧
      (∀ A, insert A.transpose (x i) = insert A (x i)) ∧
      insert 1 (x i) = 0

theorem isPolarized_of_conserved {G : ScalarStressKernel 2 (Fin 2)}
    (hg : G.IsConservedTraceless) : IsPolarized G := by
  intro n l x hx i
  obtain ⟨hl, hs, ht, _⟩ := hg n l x hx i
  exact ⟨hl, hs, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
