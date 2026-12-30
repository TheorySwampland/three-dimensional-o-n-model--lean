module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Family

/-! Four displaced readings on a thermal cylinder with arbitrary
external Gram factors and independent signed filters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner

open UniqueCFT.Entropy Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Inner (Family Slot)
open Equator.Loop.Time.Light.Slab.Chess (openPath)
open scoped Matrix Matrix.Norms.L2Operator

variable (β : Length.Band) {n : ℕ} (F : Family n) (T d : ℕ+) (h : ℕ)

def insertion (x : Fin (h+1) → Flat.Layer n T (2*d)) (i : Slot) (j : ℤ) : ℂ :=
  let u := F.layer T d h x i (F.start i j)
  let v := F.layer T d h x i (F.start i j + 1)
  if F.rev i then Strip.Plate.read β (F.probe i) v u else Strip.Plate.read β (F.probe i) u v

def value (x : Fin (h+1) → Flat.Layer n T (2*d)) : ℂ :=
  ∏ i : Slot, F.weight i (insertion β F T d h x i)

def operator {I : Type*} (G : Matrix I (Flat.Layer n T (2*d)) ℂ) : Matrix I I ℂ :=
  G * openPath (Strip.Flat.layer β n T (2*d)) h (value β F T d h) * Gᴴ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner
end
