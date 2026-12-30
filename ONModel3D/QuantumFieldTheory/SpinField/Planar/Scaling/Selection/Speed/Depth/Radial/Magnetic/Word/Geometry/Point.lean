module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the exact lattice site and actual normalization radius
of every leg, and compare the two rounding operations at a mark with
one affine map of a continuum point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical
open Critical Filter NonGaussian
open Equator.Rigid (axialUnit)
open scoped Topology
open Stress (position)

variable {s : Shape} {B : ℕ} {A T δ : ℝ} {R : Spacing} {x : Data s}

def site (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) : Atom s → Site
  | .inl i => Tree.anchor T x (.inl i)
  | .inr (i,j,p,_) => Tree.anchor T x (.inr i) + Collision.cell (Cut.Lattice.atMark R T B x i j) p

def meshAt (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) : Atom s → Spacing
  | .inl i => Identify.leg_mesh (spacing T) (x.1 i).2.1
  | .inr (i,j,_,_) => Cut.Lattice.atMark R T B x i j

def width (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (u : Atom s) :=
  (spacing T).val / (meshAt R T B x u).val

theorem field_apply {ν : Collision.State} (hν : IsFreeBoundaryState betaChi ν)
    (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (u : Atom s) (σ : SpinConfiguration 2) :
    Cut.Lattice.field hν R T B x u σ =
      (axialUnit hν (meshAt R T B x u)).val * (σ (site R T B x u)).val (color x u) := by
  rcases u with i | ⟨i,j,p,k⟩
  · simp only [Cut.Lattice.field,Tree.leg,Function.comp_apply,StatisticalMechanics.shift,
      add_zero,meshAt,site,color]
  rfl

theorem cell (a : Spacing) (x : Point 2) :
    radius (position a (Collision.cell a x) - x) ≤ 2*a.val := by
  have hh := Collision.rounded_dist a x
  rw [dist_eq_norm] at hh
  exact (Collision.Ring.radius_le_two_norm _).trans (mul_le_mul_of_nonneg_left hh two_pos.le)

/-- For a template leg the center is first rounded on the ambient
mesh, and its local coordinate on the mesh of the marked wall. -/
theorem shifted (a b : Spacing) (x p : Point 2) {r : ℝ} (hr : a.val/b.val ≤ r) :
    radius (position a (Collision.cell a x + Collision.cell b p) - (x + r • p)) ≤
      4*a.val + (r - a.val/b.val) * radius p := by
  let t := a.val/b.val
  have hh : 0 < t := div_pos a.property b.property
  have he : position a (Collision.cell a x + Collision.cell b p) =
      position a (Collision.cell a x) + t • position b (Collision.cell b p) := by
    have ht : t * b.val = a.val := div_mul_cancel₀ _ b.property.ne'
    funext i
    simp only [position,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,mul_add,← mul_assoc,ht]
  let z := position a (Collision.cell a x)
  let w := position b (Collision.cell b p)
  have h₁ := radius_triangle (z+t • w) (z+t • p) (x+t • p)
  have h₂ := radius_triangle (z+t • w) (x+t • p) (x+r • p)
  rw [add_sub_add_left_eq_sub,← smul_sub,Stress.Geometry.radius_smul hh.le,
    add_sub_add_right_eq_sub] at h₁
  rw [radius_distance_comm (x+t • p) (x+r • p),add_sub_add_left_eq_sub,← sub_smul,
    Stress.Geometry.radius_smul (sub_nonneg.mpr hr)] at h₂
  have hm : t * radius (w-p) ≤ 2*a.val := by
    refine (mul_le_mul_of_nonneg_left (cell b p) hh.le).trans_eq ?_
    rw [mul_left_comm,show t * b.val = a.val from div_mul_cancel₀ _ b.property.ne']
  rw [he]
  change radius (z + t • w - (x+r • p)) ≤ 4*a.val + (r-t) * radius p
  have hz : radius (z - x) ≤ 2*a.val := cell a x
  linarith only [h₁,h₂,hm,hz]

theorem width_leg (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (i : Leg s) :
    width R T B x (.inl i) = (x.1 i).2.1.val := by
  change (spacing T).val / ((x.1 i).2.1.val⁻¹ * (spacing T).val) = _
  have ha : 0 < (spacing T).val := (spacing T).property
  have hi : 0 < (x.1 i).2.1.val := (x.1 i).2.1.property
  field_simp

theorem width_mark (h : Tree.Fits R T A B x) (i : Chain s) (j : ℕ) (p : Point 2) (k : Fin 2) :
    R.val * width R T B x (.inr (i,j,p,k)) =
      (B:ℝ)^j * ((spacing T).val * Tree.entry R T B x (.inr i)) := by
  have h₀ : 0 < Cut.Lattice.wall R T B x i j :=
    Nat.mul_pos (Nat.pow_pos h.pos) (h.entry_pos _)
  rw [width,meshAt,Cut.Lattice.atMark,Eliminate.sampleMesh_val R h₀,
    div_div_eq_mul_div,mul_div_cancel₀ _ R.property.ne',Cut.Lattice.wall,Nat.cast_mul,Nat.cast_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
