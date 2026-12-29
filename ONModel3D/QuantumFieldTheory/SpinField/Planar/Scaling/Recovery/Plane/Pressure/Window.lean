module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated

/-! Compare one block increment of the pressure to the free increment in a larger box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

def patch (p : Site →+ T) (c : T) (r : ℕ) := (box r).image (place p c)

def value (p : Site →+ T) (A : Finset T) : ℝ := Real.log (partition p A)

def center (r : ℕ) : ↥(box (4*r)) :=
  ⟨0, Critical.mem_box_norm.mpr (by simp)⟩

def price (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) : ℝ :=
  Real.log (total (center r) (retained p c (box (4*r)) A))

def change (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) : ℝ :=
  price p c r (A ∪ patch p c r) - price p c r A

def Comparisons (K : ℝ) : Prop :=
  ∀ {B : Type} [AddCommGroup B] [Fintype B] [DecidableEq B]
    (p : Site →+ B) (c : B) (r : ℕ) (A : Finset B), 1 ≤ r →
    Set.InjOn p (↑(box (5*r)) : Set Site) →
    change p c r A ≤ value p (A ∪ patch p c r) - value p A ∧
    value p (A ∪ patch p c r) - value p A ≤ change p c r A + K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
