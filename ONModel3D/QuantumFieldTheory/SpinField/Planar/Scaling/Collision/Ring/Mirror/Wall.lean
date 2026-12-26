module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Definition

/-! Distances to an axis plane, with either of its two orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian QFTInfra.Foundation Replica
open Harmonic.Spatial (point unit)
open Free (Legs)

structure Wall where
  axis : Fin 3
  center : ℝ
  above : Bool

namespace Wall

variable {K : Type} (w : Wall)

def gap (x : Point 2) := if w.above then x w.axis - w.center else w.center - x w.axis

def mirror (x : Point 2) : Point 2 :=
  fun j => if j = w.axis then 2 * w.center - x j else x j

def height (n : ℕ) := ⌊2 * w.center / unit n⌋

def shelters (r : K → ℝ) (D : K → Zone) :=
  ∀ j, ∀ x ∈ (D j).region, r j / 3 ≤ w.gap x

structure Clear (n : ℕ) (r : K → ℝ) (D : K → Zone) (δ : ℝ) (P N : Legs) : Prop where
  gap : ∀ i ∈ P ++ N, δ ≤ w.gap (point n i.2)
  away : ∀ i ∈ P ++ N, ∀ j, ∀ y ∈ (D j).region,
    max δ (r j / 4) ≤ dist (point n i.2) y
  plain : ∀ i ∈ P, ∀ l ∈ N, i.1 = l.1 → δ ≤ dist (point n i.2) (point n l.2)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
