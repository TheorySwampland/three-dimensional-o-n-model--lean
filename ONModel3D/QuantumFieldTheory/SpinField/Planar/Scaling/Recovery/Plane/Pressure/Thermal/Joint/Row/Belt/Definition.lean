module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Definition

/-! An ordered pair of column layers and its pair of faces read as
single tables on the two sides of a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Joint

abbrev Spins (n : ℕ) (m y : ℕ+) := Flat.Layer n m y × Flat.Layer n m y

abbrev Faces (n : ℕ) (y : ℕ+) := Column.Layer.Face n y × Column.Layer.Face n y

def flatten (n : ℕ) (m y : ℕ+) : Spins n m y ≃ (Side m y → Angular.Bits n) where
  toFun x p := if p.1 then x.2 p.2 else x.1 p.2
  invFun x := (fun p => x (false, p), fun p => x (true, p))
  left_inv := by rintro ⟨a, b⟩; rfl
  right_inv x := by
    funext ⟨p, q⟩
    cases p <;> rfl

def rim (n : ℕ) (y : ℕ+) : Faces n y ≃ (Rim y → Angular.Bits n) where
  toFun x p := if p.1 then x.2 p.2 else x.1 p.2
  invFun x := (fun p => x (false, p), fun p => x (true, p))
  left_inv := by rintro ⟨a, b⟩; rfl
  right_inv x := by
    funext ⟨p, q⟩
    cases p <;> rfl

def cost (n : ℕ) (m y : ℕ+) (x : Spins n m y) : ℝ :=
  Column.Layer.weight n m y x.1 * Column.Layer.weight n m y x.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
