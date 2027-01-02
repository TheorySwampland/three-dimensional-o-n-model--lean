module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Overlap
import Mathlib.Tactic.Linarith

/-! Every complete tile above an occupied parent lies in the thickened set. Disjointness and the strip estimate give a strict contraction of the count up to a fixed constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse

open Finset
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay.Product (card_box)
open Stress.Fixed.Construction.Mesh.Root.Block
  (width index tile center tile_near index_mem tile_dist mem_move_box tile_disjoint mem_tile)
open Acceleration.Register (Geometry Packet size)
open Turn.Draw (Marked output)
open Join (Linked)
open scoped Classical

variable {H r u δ : ℝ} {m R : ℕ}
    {S T V U X Y : Finset Site} {x y : Site}
local notation "W" => (width m : ℝ)
set_option maxHeartbeats 850000

theorem thick_tiles (m : ℕ) (V : Finset Site) :
    (V.image (index 0 m)).biUnion (tile 0 m) ⊆ thick m V := by
  intro y hy
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  refine mem_biUnion.mpr ⟨x,hx,(mem_move_box ..).mpr ?_⟩
  rw [← dist_eq_norm]
  refine (dist_triangle y (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m (index 0 m x)) x).trans ?_
  rw [dist_comm _ x,Nat.cast_mul,Nat.cast_ofNat,two_mul]
  exact add_le_add (tile_dist hy) (tile_dist (index_mem ..))

theorem parent_volume (m : ℕ) (U : Finset Site) :
    (U.biUnion (tile 0 m)).card = U.card * (width m)^3 := by
  rw [card_biUnion]
  · simp only [tile,StatisticalMechanics.move,card_map,card_box,sum_const,nsmul_eq_mul,Nat.cast_id,width]
  exact fun _ _ _ _ h => tile_disjoint 0 m h

theorem parent_fraction (g : Geometry m H r u δ) (h : Linked H {0} V) :
    2 * (V.image (index 0 m)).card ≤ 16 + V.card := by
  have he := card_le_card (thick_tiles m V)
  rw [parent_volume] at he
  have hv : (V.image (index 0 m)).card * W^3 ≤ 8*W^3 + V.card*(W^3/2) := by
    refine le_trans ?_ (thick_bound g h)
    exact_mod_cast he
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) g.broad
  have hh : 2*((V.image (index 0 m)).card:ℝ) ≤ 16 + (V.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hw 3)
    linarith only [hv]
  exact_mod_cast hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
