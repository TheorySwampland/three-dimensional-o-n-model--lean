module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Advance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the true satellite wall with the exact integer radius of its
own mark, absorbing the rounding error at the first link. -/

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

include hf in
theorem wall_large (i : Chain (Contact.form t)) (k : ℕ) :
    8 ≤ Cut.Lattice.wall R T B (scene t) i k :=
  (hf.large (.inr i)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hf.pos))

include hf hF hb hρ in
theorem ratio (i : Chain (Contact.form t)) (k : ℕ) (z : Point 2) (c : Fin 2) :
    32 * largeWall ρ b T t (.inr (i,k,z,c)) ≤ Cut.Lattice.wall R T B (scene t) i k := by
  have hu := largeWall_le hb ρ T (.inr (i,k,z,c) : Cut.Atom (Contact.form t))
  rw [unit] at hu
  have hh := mul_le_mul_of_nonneg_right hρ
    (Magnetic.Word.Geometry.scale_pos F.ratio.property (scene t) i k).le
  rw [scale,congrArg (fun a : ℝ => a^k) hF] at hu hh
  have he := Tree.le_entry R T B (scene t) (.inr i)
  change R.val * (((scene t).2 i).2.val * (B:ℝ)^0) < _ at he
  rw [pow_zero,mul_one] at he
  have hn := mul_le_mul_of_nonneg_left
    (show (8:ℝ) ≤ Tree.entry R T B (scene t) (.inr i) by exact_mod_cast hf.large (.inr i))
    (spacing T).property.le
  have hp : 0 ≤ (B:ℝ)^k := by positivity
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Cut.Lattice.wall,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply (mul_le_mul_iff_right₀ (spacing T).property).mp
  linarith only [hu,hh,mul_le_mul_of_nonneg_right he.le hp,mul_le_mul_of_nonneg_right hn hp,
    mul_nonneg (spacing T).property.le hp]

theorem site_difference (R : Spacing) (T : ℝ) (B : ℕ)
    (t : F.Tone) (i : Chain (Contact.form t)) (k : ℕ) (z : Point 2) (c : Fin 2) :
    siteAt R T B t (.inr (i,k,z,c)) - physical T B t i =
      Collision.cell (Cut.Lattice.atMark R T B (scene t) i k) z := by
  rw [siteAt,physical,sub_sub_sub_cancel_right,site,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
