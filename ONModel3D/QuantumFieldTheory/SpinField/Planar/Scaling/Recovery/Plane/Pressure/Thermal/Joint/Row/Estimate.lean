module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

/-! The common four-hole bound with the inner aperture kept short and the exterior fully extended. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Filter StatisticalMechanics
open Balance.Heat.Board.Pillow (Active)
set_option synthInstance.maxSize 1024

def Estimate : Prop :=
  ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b u v t : ℕ+) (q L g : ℕ),
      2*R.val ≤ d.val → d.val ≤ C*R.val → 2*R.val ≤ a.val → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val → b ≤ u → b ≤ v →
      2 ≤ q → L = q*d.val-g → Odd g → t.val = 2*L+2*g →
      2*R.val ≤ d.val-g-1 → R.val ≤ L → R.val ≤ g →
        ∀ᶠ n in atTop, ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
          ∀ a' c' : ℕ+,
            let Z := Stretch.Single.value d a' b c' L g n h
            let Z₄ := Balance.Optimize.price (Stretch.outer d a u v L g n) h⁻¹
            Z^4 * Z₄ * Real.exp (8*d.val*((u.val-b.val : ℕ):ℝ)*t.val*Flat.pressure) ≤
              Real.exp (2*(2*d+2*a : ℕ+).val*(2*u+2*v : ℕ+).val*t.val*Flat.pressure +
                K q*((b.val:ℝ)+g)+ε*R.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
