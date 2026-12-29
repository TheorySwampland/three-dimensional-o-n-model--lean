module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Basic

/-! # Four displaced quantum insertions in the open y transfer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


abbrev Slot := ZMod 2 × ZMod 2

/-- The first index is the reflected x-cell, the second is the time slot.
Both orientations and both signs of the displacement are allowed. -/
structure Family (n : ℕ) where
  probe : Slot → Probe n
  pose : Slot → Pose
  time : Slot → ℤ
  rev : Slot → Bool
  neg : Slot → Bool
  weight : Slot → ((ℤ → ℂ) →ₗ[ℂ] ℂ)

namespace Family

variable {n : ℕ} (F : Family n)

/-- Lower endpoint of the occupied time edge. -/
def start (i : Slot) (j : ℤ) : ℤ :=
  F.time i + if F.neg i then -2*j else 2*j

variable (T d : ℕ+) (h : ℕ)

/-- The open variable is y. A section is indexed by time and x. -/
def layer (x : Fin (h+1) → Flat.Layer n T (2*d)) (i : Slot) (t : ℤ) (z : Sweep.Site) :
    Angular.Bits n :=
  x (Angular.cellIndex h ((F.pose i).atSite z 1))
    ((t : ZMod T.val),((F.pose i).atSite z 0 : ZMod (2*d).val))

def insertion (x : Fin (h+1) → Flat.Layer n T (2*d)) (i : Slot) (j : ℤ) : ℂ :=
  let u := F.layer T d h x i (F.start i j)
  let v := F.layer T d h x i (F.start i j + 1)
  if F.rev i then (F.probe i).read v u else (F.probe i).read u v

/-- Four independent signed sums on a genuine open cylinder. -/
def value (x : Fin (h+1) → Flat.Layer n T (2*d)) : ℂ :=
  ∏ i : Slot, F.weight i (F.insertion T d h x i)

/-- The two outside Gram factors carry the two remaining half steps. -/
def operator {I : Type*}
    (G : Matrix I (Flat.Layer n T (2*d)) ℂ) : Matrix I I ℂ :=
  G * openPath (Flat.layer n T (2*d)) h (F.value T d h) * Gᴴ

/-- The interior readings stay a positive distance from the edges of
each tilted plate. The full extent of each reading includes one spacing
for its incident bonds. -/
structure Fits (D E R : ℕ) (τ : ℤ) : Prop where
  time : ∀ i : Slot, |F.time i - (τ + ((T.val/2:ℕ):ℤ)*i.2.val)| ≤ R
  across : ∀ i : Slot, ∀ z ∈ (F.probe i).region,
    |2*((F.pose i).atSite z 0 - (d.val:ℤ)*i.1.val) - (d.val:ℤ)| + 32*R ≤ D
  height : ∀ i : Slot, ∀ z ∈ (F.probe i).region,
    |2*(F.pose i).atSite z 1 - (h+1:ℤ)| + 32*R ≤ E

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
