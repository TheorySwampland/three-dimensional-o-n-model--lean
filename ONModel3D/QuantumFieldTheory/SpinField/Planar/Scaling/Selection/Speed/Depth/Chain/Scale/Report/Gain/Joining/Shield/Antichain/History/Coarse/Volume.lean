module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The volume of a lattice cube of radius twice the cell radius grows by at most half a parent volume when its center moves along one allowed edge. -/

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

def thick (m : ℕ) (V : Finset Site) : Finset Site :=
  V.biUnion fun x => StatisticalMechanics.move x (box (2*m))

theorem moved_volume (x : Site) (R : ℕ) :
    ((StatisticalMechanics.move x (box R)).card:ℝ) = (2*(R:ℝ)+1)^3 := by
  rw [StatisticalMechanics.move,card_map,card_box]
  norm_num

theorem width_reserve (g : Geometry m H r u δ) : 96*H ≤ W := by
  linarith only [g.large,g.positive,div_nonneg g.radius g.step.le,
    mul_le_mul_of_nonneg_right g.thin (Nat.cast_nonneg (α:=ℝ) (width m))]

theorem cubic_strip {a b v : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hv : a ≤ 2*v)
    (hh : 24*(a-b) ≤ v) :
    a^3 ≤ b^3 + v^3/2 := by
  have hp := hb.trans ha
  have ht := hp.trans hv
  have ht' : a*a + a*b + b*b ≤ 12*v^2 := by
    linarith only [mul_self_le_mul_self hp hv,mul_self_le_mul_self hb (ha.trans hv),
      mul_le_mul hv (ha.trans hv) hb ht]
  linarith only [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hh (sq_nonneg v)]

theorem volume_strip (g : Geometry m H r u δ) (x : Site) :
    ((StatisticalMechanics.move x (box (2*m))).card:ℝ) ≤
      ((StatisticalMechanics.move x (box (2*m-⌈H⌉₊))).card:ℝ) + W^3/2 := by
  have hh : (⌈H⌉₊ : ℝ) ≤ 2*H := by
    linarith only [Nat.ceil_lt_add_one g.positive.le,g.one]
  have he := width_reserve g
  have hv : W = 2*(m:ℝ)+1 := by simp [width]
  have hm : ⌈H⌉₊ ≤ 2*m := (Nat.cast_le (α:=ℝ)).mp (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hh,g.one,he,hv])
  rw [moved_volume,moved_volume,Nat.cast_sub hm]
  apply cubic_strip
  · exact add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Nat.cast_le.mpr hm))) zero_le_one
  · linarith only [Nat.cast_nonneg (α:=ℝ) ⌈H⌉₊]
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hv]
  linarith only [hh,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Coarse
end
