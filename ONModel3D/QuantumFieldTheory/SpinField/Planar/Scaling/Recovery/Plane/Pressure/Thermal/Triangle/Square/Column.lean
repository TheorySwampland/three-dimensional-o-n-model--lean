module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Definition

/-! The angular spin at one spatial site forms a periodic time column.
Neighboring columns interact through a product Gram kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab

abbrev Column (L : ℕ+) (n : ℕ) := ZMod L.val → Angular.Bits n

def verticalWeight (L : ℕ+) (n : ℕ) (q : Column L n) : ℝ :=
  ∏ y, Double.bond n (q y) (q (y+1))

def link (L : ℕ+) (n : ℕ) (q r : Column L n) : ℝ :=
  ∏ y, Double.bond n (q y) (r y)

def leg (L : ℕ+) (n : ℕ) (q r : Column L n) : ℝ :=
  Layer.legs n q r

theorem leg_sum (L : ℕ+) (n : ℕ) (q r : Column L n) :
    (∑ w, leg L n q w * leg L n r w) = link L n q r := by
  refine (Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
    (fun _ _ => rfl)).trans (Layer.legs_eq n q r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
