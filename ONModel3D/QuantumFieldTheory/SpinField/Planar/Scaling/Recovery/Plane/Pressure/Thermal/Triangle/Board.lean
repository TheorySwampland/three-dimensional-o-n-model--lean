module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Definition

/-! A column carries all spins in the periodic direction. Each square
records the two halves of one folded triangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

abbrev Wire (m : ℕ+) (C : Type) := Fin m.val → C
abbrev Field (m : ℕ+) (C : Type) := Fin m.val → Wire m C

variable (m : ℕ+) {C : Type}

def deep : Fin m.val := ⟨m.val-1,by have := m.pos; omega⟩

def turn (q : Field m C) : Field m C := fun i j => q j i

def through (B : C → C → ℝ) (q : Field m C) : ℝ :=
  ∏ i, ∏ j, if i.val+1 < m.val then B (q i j) (q (i+1) j) else 1

def bulk (V : C → ℝ) (B : C → C → ℝ) (q : Field m C) : ℝ :=
  (∏ i, ∏ j, V (q i j)) * through m B q * through m B (turn m q)

def sewn (V : C → ℝ) (B : C → C → ℝ) (q r : Field m C) : ℝ :=
  bulk m V B q * bulk m V B r *
    (∏ i, B (q 0 i) (q i 0)) * (∏ i, B (r 0 i) (r i 0)) *
    (∏ i, B (q (deep m) i) (r (deep m) i)) * (∏ i, B (q i (deep m)) (r i (deep m)))

def board [Fintype C] (V : C → ℝ) (B : C → C → ℝ) : ℝ :=
  (Fintype.card (Field m C) : ℝ)⁻¹ ^ 2 * ∑ q, ∑ r, sewn m V B q r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
