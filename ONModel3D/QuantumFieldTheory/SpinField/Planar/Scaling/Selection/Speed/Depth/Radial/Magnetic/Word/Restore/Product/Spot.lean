module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A marked observation starts on its assigned sphere. Smaller spheres are concentric with the actual microscopic observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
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

structure Spot where
  x : Point 2
  y : Point 2
  r : Spacing
  R : ℝ
  color : Fin 2
  large : 64*r.val ≤ R
  near : 8*radius (x-y) ≤ R

namespace Spot

variable (p : Spot)

def origin (j : ℕ) := if j = 0 then p.y else p.x
def size (t : ℝ) (j : ℕ) := p.R / t^j
def shell (t : ℝ) (j : ℕ) := band (p.origin j) (p.size t j)
def outside (t : ℝ) (j : ℕ) := beyond (p.origin j) (p.size t j)

theorem start : 0 < p.R := (mul_pos (by norm_num) p.r.property).trans_le p.large

theorem size_pos (ht : 4 ≤ t) (j : ℕ) : 0 < p.size t j :=
  div_pos p.start (pow_pos (by linarith) _)

theorem size_zero (t : ℝ) : p.size t 0 = p.R := by simp [size]

theorem next (ht : 4 ≤ t) (j : ℕ) : p.size t j = t * p.size t (j+1) := by
  have ht' : t ≠ 0 := by linarith
  rw [size,size,pow_succ']
  field_simp

theorem shorter (ht : 4 ≤ t) (j : ℕ) : 4*p.size t (j+1) ≤ p.size t j :=
  (mul_le_mul_of_nonneg_right ht (p.size_pos ht (j+1)).le).trans_eq (p.next ht j).symm

theorem close (ht : 4 ≤ t) (j : ℕ) :
    8*radius (p.x-p.origin j) ≤ p.size t j := by
  cases j with
  | zero => rw [size_zero]; exact p.near
  | succ j =>
    change 8*radius (p.x-p.x) ≤ _
    simpa [radius] using (p.size_pos ht (j+1)).le

theorem inside (ht : 4 ≤ t) (j : ℕ) :
    p.shell t (j+1) ⊆ within (p.origin j) (p.size t j) := by
  intro z hz
  change radius (z-p.origin j) ≤ p.size t j/2
  have hz' : radius (z-p.x) < p.size t (j+1) := hz.2
  linarith! only [hz',radius_triangle z p.x (p.origin j),p.close ht j,p.shorter ht j,p.size_pos ht j]

theorem apart (ht : 4 ≤ t) (j : ℕ) : p.shell t j ⊆ p.outside t (j+1) := by
  intro z hz
  change p.size t (j+1) ≤ radius (z-p.x)
  have hz' : p.size t j/2 < radius (z-p.origin j) := hz.1
  linarith! only [hz',radius_triangle z p.x (p.origin j),p.close ht j,p.shorter ht j,p.size_pos ht j]

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
