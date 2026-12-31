module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Word
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! Descend to a pixel by pulling its compact test through the actual sequence of child offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root
variable {i j : Index} {y z : Site} {x : Point 2} {n : ℕ}

def address (m : ℕ) : ℕ → Site → Index → Index
  | 0, _, i => i
  | n+1, z, i => address m n (Block.index 0 m z) (digit m (offset m z) i)

def ancestor (m : ℕ) : ℕ → Site → Site
  | 0, z => z
  | n+1, z => ancestor m n (Block.index 0 m z)

theorem ancestor_child (m n : ℕ) (z : Site) (d : ↥(box m)) :
    ancestor m (n+1) (child m z d) = ancestor m n z := by
  rw [ancestor,Block.mem_tile.mp (child_mem m z d)]

theorem tree_address (Δ : ℝ) (m : ℕ) (v : Index → ℝ) (n : ℕ) (z : Site) (i : Index) :
    tree Δ m v n z i = factor Δ m ^ n * v (address m n z i) := by
  induction n generalizing z i with
  | zero => simp [tree,address]
  | succ n ih => rw [tree,descend,ih,address,pow_succ',mul_assoc]

theorem strict (h : i.val x ≠ 0) : ‖x‖ < 1/2 := by
  have hs : Function.support i.val ⊆ Metric.closedBall (0 : Point 2) (1/2) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hy (i.property.2 y h.not_ge)
  have hu := i.val.continuous.isOpen_support.subset_interior_iff.mpr hs
  rw [interior_closedBall _ (by norm_num)] at hu
  simpa only [Metric.mem_ball,dist_zero_right] using hu h

theorem digit_unique {d e : ↥(box m)}
    (hi : (digit m d i).val x ≠ 0) (hj : (digit m e j).val x ≠ 0) : d = e := by
  have hh := strict (i := i) (x := (width m:ℝ) • x - embed d.val) hi
  have he := strict (i := j) (x := (width m:ℝ) • x - embed e.val) hj
  have ht := norm_sub_le_norm_sub_add_norm_sub (embed d.val) ((width m:ℝ) • x) (embed e.val)
  rw [← map_sub,embed_norm,norm_sub_rev (embed d.val)] at ht
  have ha : ‖d.val - e.val‖ < 1 := by linarith only [ht,hh,he]
  refine Subtype.ext (funext fun k => ?_)
  have h := (norm_le_pi_norm _ k).trans_lt ha
  rw [Pi.sub_apply,Int.norm_eq_abs,← Int.cast_abs] at h
  have h' : |d.val k-e.val k| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
