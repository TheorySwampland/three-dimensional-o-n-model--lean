module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Commutator

/-! A primary vector tested on the dense magnetic words. These are scalar
identities against explicit word derivatives, without any implicit domain
assumption for an unbounded operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux

open QFTInfra.CFT
open Insertion.Radial

structure WeakVector (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ)
    (q : Fin 3 → Space G Δ) : Prop where
  dilation : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∀ a,
    ⟪q a, D G Δ l x⟫_ℝ = d * ⟪q a, state G Δ l x⟫_ℝ
  primary : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∀ a j,
    ⟪q a, P G Δ l x j⟫_ℝ = 0
  rotation : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Good x → ∀ a i j,
    ⟪q a, M G Δ l x i j⟫_ℝ =
      ⟪(if a = i then q j else 0) - (if a = j then q i else 0), state G Δ l x⟫_ℝ

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
