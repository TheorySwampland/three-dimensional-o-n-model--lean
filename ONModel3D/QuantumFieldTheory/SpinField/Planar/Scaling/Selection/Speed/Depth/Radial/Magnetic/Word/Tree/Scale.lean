module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical input and output radii of a branch. Rounding the
innermost wall alone preserves each interior ratio exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress
open QFTInfra.Foundation (Point radius)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}

def entry (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (i : Branch s) : ℕ :=
  Wall.radius R T (size (B:ℝ) x (first i))

def exitAt (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (i : Branch s) : ℕ :=
  B^(Lattice.extra i) * entry R T B x i

def anchor (T : ℝ) (x : Data s) (i : Branch s) : Site :=
  Lattice.origin (spacing T) x i

theorem entry_le (hB : 0 < B) (R : Spacing) (T : ℝ) (x : Data s) (i : Branch s) :
    (spacing T).val * entry R T B x i ≤ R.val * size B x (first i) := by
  have h := positive (Nat.cast_pos.mpr hB) x (first i)
  have hk : 0 < R.val := R.property
  change Real.exp (-T) * (⌊R.val * (size B x (first i) * Real.exp T)⌋₊:ℝ) ≤ _
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (Nat.floor_le (by positivity)).trans_eq (by ring)

theorem le_entry (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (i : Branch s) :
    R.val * size B x (first i) < (spacing T).val * (entry R T B x i + 1 : ℝ) := by
  change _ < Real.exp (-T) * ((⌊R.val * (size B x (first i) * Real.exp T)⌋₊:ℝ) + 1)
  rw [Real.exp_neg,lt_inv_mul_iff₀ (Real.exp_pos _)]
  exact lt_of_eq_of_lt (by ring) (Nat.lt_floor_add_one (R.val * (size B x (first i) * Real.exp T)))

theorem exit_le (hB : 0 < B) (R : Spacing) (T : ℝ) (x : Data s) (i : Branch s) :
    (spacing T).val * exitAt R T B x i ≤ R.val * size B x (last i) := by
  rw [exitAt,Nat.cast_mul,Nat.cast_pow,Lattice.size_last,mul_left_comm,
    mul_left_comm R.val]
  exact mul_le_mul_of_nonneg_left (entry_le hB R T x i) (by positivity)

theorem entry_exit (hB : 0 < B) (R : Spacing) (T : ℝ) (x : Data s) (i : Branch s) :
    entry R T B x i ≤ exitAt R T B x i := Nat.le_mul_of_pos_left _ (Nat.pow_pos hB)

/-- The center is rounded to one lattice site. The constants compare the
Euclidean radius on physical coordinates with the lattice cube norm. -/
theorem anchor_distance (T : ℝ) (x : Data s) (i j : Branch s) :
    let a := (spacing T).val
    let d := dist (anchor T x i) (anchor T x j)
    let r := radius (center x (first i) - center x (first j))
    a * d ≤ r + 2*a ∧ r ≤ 4 * (a*d) + 4*a := by
  let b := spacing T
  let u := anchor T x i
  let v := anchor T x j
  let U := center x (first i)
  let V := center x (first j)
  have hu : dist (position b u) U ≤ b.val := Collision.rounded_dist b U
  have hv : dist (position b v) V ≤ b.val := Collision.rounded_dist b V
  have h₁ : b.val * dist u v ≤ dist (position b u) (position b v) := by
    rw [dist_eq_norm,dist_eq_norm,← Lattice.position_sub]
    exact Current.Lattice.Layer.norm_position _ _
  have h₂ : dist (position b u) (position b v) ≤ 2 * (b.val * dist u v) := by
    rw [dist_eq_norm]
    exact (Collision.norm_le_radius _).trans (Lattice.position_radius_le b u v)
  have h₃ : dist U V ≤ radius (U - V) := by
    rw [dist_eq_norm]
    exact Collision.norm_le_radius _
  have h₄ : radius (U - V) ≤ 2 * dist U V := by
    rw [dist_eq_norm]
    exact Collision.Ring.radius_le_two_norm _
  change b.val * dist u v ≤ radius (U-V) + 2*b.val ∧
    radius (U-V) ≤ 4 * (b.val * dist u v) + 4*b.val
  constructor
  · linarith only [h₁,hu,hv,h₃,dist_triangle (position b u) U (position b v),
      dist_triangle U V (position b v),dist_comm V (position b v)]
  linarith only [h₂,hu,hv,h₄,dist_triangle U (position b u) V,
    dist_triangle (position b u) (position b v) V,dist_comm U (position b u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
