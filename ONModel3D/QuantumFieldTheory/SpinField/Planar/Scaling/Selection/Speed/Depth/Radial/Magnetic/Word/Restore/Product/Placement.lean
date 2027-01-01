module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Spot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Ring
import Mathlib.Tactic.Linarith

/-! One placement rule covers a lattice marker and a rescaled magnetic test. The outside ball remains unchanged when a leg is switched. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}

open Network.Diagram (radius_triangle radius_distance_comm)

variable {t : ℝ} {j n : ℕ}
open Recovery.Letter
open SiteData (motif motif_measurable motif_le local_motif shadow_le Budget)
variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)} {b : ℝ}
open Meet.Marker (mix portions)
open Meet.Calibration (normalized)
open SiteData (point unit)
open Real
variable {I : Type} {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2}
    {r₀ : Spacing} {D₀ u : I → ℝ} {ℓ B : ℝ}

structure Placement (m g : ℕ) (a : I → Signal.Mark) (z : I → Point 2) (r₀ : Spacing) : Prop where
  tiny : r₀.val ≤ 1
  large : ∀ i, 64 ≤ scale m g (a i)
  rounded : ∀ i, radius (z i-center (a i)) ≤ 2
  apart : ∀ i k, i ≠ k →
    16 * (scale m g (a i) + scale m g (a k)) ≤ radius (center (a i)-center (a k))

namespace Placement

variable (h : Placement m g a z r₀)

def roundedSpot (i : I) : Spot where
  x := center (a i)
  y := center (a i)
  R := scale m g (a i)
  color := (a i).2.2
  r := unit
  large := by simpa [unit] using h.large i
  near := by
    rw [sub_self,show radius (0 : Point 2) = 0 by simp [radius],mul_zero]
    exact (by norm_num : (0:ℝ) ≤ 64).trans (h.large i)

def exactSpot (i : I) : Spot where
  x := z i
  y := center (a i)
  R := scale m g (a i)
  color := (a i).2.2
  r := r₀
  large := by linarith only [h.tiny,h.large i]
  near := by linarith only [h.rounded i,h.large i]

variable [DecidableEq I]

def choose (F : Finset I) (i : I) := if i ∈ F then h.roundedSpot i else h.exactSpot i

theorem wide (F : Finset I) (i k : I) (hi : i ≠ k) :
    16 * ((h.choose F i).R + (h.choose F k).R) ≤
      radius ((h.choose F i).y - (h.choose F k).y) := by
  unfold choose
  split <;> split <;> exact h.apart i k hi

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
