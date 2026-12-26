module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Definition

/-! Three positive labels at the far-end highest degree. The negative
word stays fixed. Its geometry does not enter polarization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open List (replicate)

variable {I : Type} (F : Stable.Data I) (n : List I)

/-- All powers of order at least three in any zero-sum direction
vanish at the second label. -/
def Divides (x y z : I) (d : ℕ) : Prop :=
  ∀ g : Fin 3 → ℝ, (∑ i, g i) = 0 → ∀ {j : ℕ}, 3 ≤ j → j ≤ d+1 →
    Stable.eval F ![x,y,z] (fun i => ↑(g i)) (replicate (d+1-j) y) n j = 0

/-- The word with i positive labels at x and the rest at y. -/
def D (x y : I) (d i : ℕ) : ℝ :=
  (F (replicate i x ++ replicate (d+1-i) y) n).re

/-- A single positive label at y besides the d labels at x. -/
def K (x y : I) (d : ℕ) : ℝ := (F (replicate d x ++ [y]) n).re

/-- One additional positive label at z besides the d labels at x and y. -/
def marked (x y z : I) (d i : ℕ) : ℝ :=
  (F (replicate i x ++ replicate (d-i) y ++ [z]) n).re

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
end
