module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Packed

/-! A pointwise target along independently shrinking widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

variable {k m : ℕ}

def Shrinks (w : ℕ → Fin k → ℝ) : Prop :=
  ∀ i, Tendsto (fun j => w j i) atTop (𝓝[>] 0)

/-- Only pointwise information at a fixed separated configuration
is requested. In particular a common rate is not needed. -/
def Pointwise (K : Kernel 2) (Δ B : ℝ) (A : Fin k → Tensor)
    (l : Fin m → Fin 2) (H : Config 2 (k+m) → ℝ) : Prop :=
  ∀ w : ℕ → Fin k → ℝ, Shrinks w → ∀ y, Function.Injective y →
    Tendsto (fun j => packed K Δ B A (w j) l y) atTop (𝓝 (H y))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
