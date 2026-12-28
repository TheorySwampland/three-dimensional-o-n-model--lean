module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Point.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Prim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

/-! Spin-two primary identities tested against magnetic words.
The spin action applies to both indices of the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

def part (a b : Fin 3) : Tensor :=
  Splitting.symmetricPart (Matrix.single a b 1)

def tensor (K₀ : Kernel 2) (Δ B : ℝ) (a b : Fin 3) : Space (magneticExtension K₀) Δ :=
  Shear.stressState (magneticExtension K₀) Δ B (part a b)

def action (q : Fin 3 → Fin 3 → Space G Δ) (a b i j : Fin 3) : Space G Δ :=
  ((if a = i then q j b else 0) - (if a = j then q i b else 0)) +
    ((if b = i then q a j else 0) - (if b = j then q a i else 0))

structure WeakTensor (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (q : Fin 3 → Fin 3 → Space G Δ) : Prop where
  dilation : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∀ a b,
    ⟪q a b, D G Δ l x⟫_ℝ = 3 * ⟪q a b, state G Δ l x⟫_ℝ
  primary : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∀ a b i,
    ⟪q a b, P G Δ l x i⟫_ℝ = 0
  rotation : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∀ a b i j,
    ⟪q a b, M G Δ l x i j⟫_ℝ = ⟪action q a b i j, state G Δ l x⟫_ℝ

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
