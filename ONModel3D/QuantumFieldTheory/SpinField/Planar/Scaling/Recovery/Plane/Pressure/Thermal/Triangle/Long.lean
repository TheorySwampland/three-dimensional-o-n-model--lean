module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rank

/-! The actual long column rank bound at the common angular depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Filter StatisticalMechanics
open Balance.Joint Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab

theorem rank (q : ℕ) (hq : 2 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (m d b : ℕ+) (g : ℕ),
        Even m.val → Even d.val → Even (d.val-g-1) →
        2*R.val ≤ m.val → m.val ≤ C*R.val → 2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ d.val-g-1 → R ≤ b → b.val ≤ C*R.val →
        ∀ᶠ n in atTop,
          Column.Rank (Time.interval (Column.Layer.layer n m b) (q*d.val-g))
            (Real.exp ((m.val : ℝ)*((q*d.val-g : ℕ) : ℝ)*b.val*Flat.pressure+K*b.val+ε*R.val)) :=
  rank_of_rectangle rectangle q hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
