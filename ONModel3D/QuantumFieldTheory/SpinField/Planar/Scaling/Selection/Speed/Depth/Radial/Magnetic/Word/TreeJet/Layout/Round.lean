module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Relative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The template is rounded in the local wall mesh. Quantify the room
on both sides before adding the satellite radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

open Magnetic.Word.Geometry (site)
variable {z : Point 2} {c : Fin 2}
    (hf : Tree.Fits R T F.protect B (scene t))
    (hF : F.ratio.val = (B:ℝ)) (hb : b.unit.val ≤ 1)
    (hρ : 64 * ρ.val ≤ R.val)
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k
local notation "u₀" => (Sum.inr (i,k,z,c) : Cut.Atom (Contact.form t))

theorem rounded_norm (a : Spacing) (z : Point 2) :
    ‖position a (Collision.cell a z)‖ = a.val * ‖Collision.cell a z‖ := by
  have h := position_dist a (Collision.cell a z) 0
  rw [show position a 0 = 0 by ext; simp [position],dist_zero_right,sub_zero] at h
  exact h

theorem local_upper {n : ℕ} (hn : 8 ≤ n) (hz : radius z ≤ R.val/16) :
    ‖Collision.cell (Eliminate.sampleMesh R n) z‖ ≤ (n:ℝ)/16 + 1 := by
  let a := Eliminate.sampleMesh R n
  have hp := show 0 < n by omega
  have he : a.val * n = R.val := by
    rw [show a.val = _ from Eliminate.sampleMesh_val R hp,div_mul_cancel₀ _
      (Nat.cast_pos.mpr hp).ne']
  have hi : dist (position a (Collision.cell a z)) z ≤ a.val := Collision.rounded_dist a z
  apply (mul_le_mul_iff_right₀ a.property).mp
  rw [← rounded_norm,mul_add,mul_one,← mul_div_assoc,he]
  rw [add_comm (R.val/16) a.val]
  exact (norm_le_norm_sub_add _ z).trans
    (add_le_add (by rw [← dist_eq_norm]; exact hi) ((Collision.norm_le_radius _).trans hz))

theorem local_lower {n : ℕ} (hn : 8 ≤ n) (hR : R.val ≤ 1/4) (hz : 1 < radius z) :
    2 * (n:ℝ) - 1 < ‖Collision.cell (Eliminate.sampleMesh R n) z‖ := by
  let a := Eliminate.sampleMesh R n
  have hp := show 0 < n by omega
  have he : a.val * n = R.val := by
    rw [show a.val = _ from Eliminate.sampleMesh_val R hp,div_mul_cancel₀ _
      (Nat.cast_pos.mpr hp).ne']
  have hi : dist (position a (Collision.cell a z)) z ≤ a.val := Collision.rounded_dist a z
  apply (mul_lt_mul_iff_right₀ a.property).mp
  rw [← rounded_norm]
  have ht := norm_le_norm_sub_add z (position a (Collision.cell a z))
  rw [← dist_eq_norm,dist_comm] at ht
  have hh := hz.trans_le (Collision.Ring.radius_le_two_norm z)
  linarith only [he,hi,ht,hh,hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
