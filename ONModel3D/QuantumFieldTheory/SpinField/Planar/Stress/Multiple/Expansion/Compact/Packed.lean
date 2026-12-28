module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Definition

/-! A common coordinate chart for the stress centers and magnetic
spectators. All stress centers precede all spectator points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

variable {k m : ℕ}

def packed (K : Kernel 2) (Δ B : ℝ) (A : Fin k → Tensor) (w : Fin k → ℝ)
    (l : Fin m → Fin 2) (v : Config 2 (k+m)) : ℝ :=
  split K Δ B k A (v ∘ Fin.castAdd m) w m l (v ∘ Fin.natAdd k)

def Clear : ∀ {k m : ℕ}, Config 2 k → (Fin k → ℝ) → Config 2 m → Prop
  | 0, _, _, _, y => Function.Injective y
  | k+1, m, X, w, y =>
    ∀ i : Insertion.Radial.Index, Clear (k := k) (m := m+2) (Fin.tail X) (Fin.tail w)
      (pair (w 0) (X 0, y) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
