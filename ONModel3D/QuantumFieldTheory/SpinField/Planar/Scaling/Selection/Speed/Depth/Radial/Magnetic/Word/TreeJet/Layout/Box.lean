module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Include the full physical box of every inner template leg. The
outer template boxes miss even the wall of the marked cube. -/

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

include hf hF hb hρ

theorem inner_box (hz : radius z ≤ R.val/16) :
    StatisticalMechanics.move (siteAt R T B t u₀ - physical T B t i)
      (box (largeWall ρ b T t u₀)) ⊆ box (n₀-1) := by
  have hn := wall_large hf i k
  have hn' : (8:ℝ) ≤ n₀ := by exact_mod_cast hn
  have hr : 32 * (largeWall ρ b T t u₀ : ℝ) ≤ n₀ := by
    exact_mod_cast ratio hf hF hb hρ i k z c
  intro x hx
  rw [Block.mem_move_box,site_difference] at hx
  rw [mem_box_norm,Nat.cast_sub (by omega : 1 ≤ n₀),Nat.cast_one]
  refine (norm_le_norm_sub_add x (Collision.cell (Cut.Lattice.atMark R T B (scene t) i k) z)).trans ?_
  refine (add_le_add hx (local_upper hn hz)).trans ?_
  linarith only [hn',hr]

theorem outer_box (hR : R.val ≤ 1/4) (hz : 1 < radius z) :
    Disjoint (StatisticalMechanics.move (siteAt R T B t u₀ - physical T B t i)
      (box (largeWall ρ b T t u₀))) (box n₀) := by
  have hn := wall_large hf i k
  have hn' : (8:ℝ) ≤ n₀ := by exact_mod_cast hn
  have hr : 32 * (largeWall ρ b T t u₀ : ℝ) ≤ n₀ := by
    exact_mod_cast ratio hf hF hb hρ i k z c
  refine disjoint_left.mpr fun x hx hy => ?_
  rw [Block.mem_move_box,site_difference,norm_sub_rev] at hx
  have hs := (norm_le_norm_sub_add _ x).trans (add_le_add hx (mem_box_norm.mp hy))
  have hl := (local_lower hn hR hz).trans_le hs
  linarith only [hn',hr,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
