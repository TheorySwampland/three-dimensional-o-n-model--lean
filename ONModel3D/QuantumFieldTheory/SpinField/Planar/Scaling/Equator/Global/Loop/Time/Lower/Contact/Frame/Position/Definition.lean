module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Tile
import Mathlib.Tactic.Positivity

/-! The large central hole, three exterior holes, and the two-hole refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

def big (r : ℝ) (hr : 0 < r) : Fin 4 → Tile :=
  ![⟨0, 2*r, by positivity⟩, ⟨⟨-20*r,0⟩, r/2, by positivity⟩,
    ⟨⟨-10*r,20*r⟩, r/2, by positivity⟩, ⟨⟨-10*r,-20*r⟩, r/2, by positivity⟩]

def cut (r : ℝ) (hr : 0 < r) (P Q : Tile) : Fin 5 → Tile :=
  ![P,Q,big r hr 1,big r hr 2,big r hr 3]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
