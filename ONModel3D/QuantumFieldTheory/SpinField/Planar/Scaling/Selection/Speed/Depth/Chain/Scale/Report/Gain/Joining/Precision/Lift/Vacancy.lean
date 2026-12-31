module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Update
import Mathlib.Tactic.Linarith

/-! Represent an optional correction of an unused parent by its
central child. Such a child cannot meet a genuine fine activity
unless that parent already occurs in its title. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Acceleration.Register (Geometry Packet title output title_singleton singleton_connected reads)
open Translation.Packet (packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {x y : Site} {A M X : Finset Site}
    {D S V : Finset (Finset Site)}

def marker (m : ℕ) (y : Site) : Finset Site := {Block.center 0 m y}

theorem marker_title (m : ℕ) (y : Site) : title m (marker m y) = {y} := by
  rw [marker,title_singleton,Block.mem_tile.mp
    (show Block.center 0 m y ∈ Block.tile 0 m y by
      rw [Block.tile,Block.mem_move_box,sub_self,norm_zero]
      exact Nat.cast_nonneg _)]

theorem marker_injective (m : ℕ) : Function.Injective (marker m) := by
  intro x y he
  have ht := congrArg (title m) he
  rw [marker_title,marker_title] at ht
  exact singleton_injective ht

theorem center_margin (g : Geometry m H r u δ) : H + 54*H ≤ m := by
  have hl := g.large.trans (mul_le_mul_of_nonneg_right g.thin (Nat.cast_nonneg _))
  rw [Block.width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hl
  linarith only [hl,g.range,div_nonneg g.radius g.step.le]

theorem marker_apart (g : Geometry m H r u δ) (hX : Count.Connected H X)
    (hy : y ∉ title m X) (hx : x ∈ X) :
    H < ‖x - Block.center 0 m y‖ := by
  by_contra! hh
  refine hy (reads hX g.positive.le hx ?_)
  rw [dist_eq_norm]
  exact (add_le_add_left hh _).trans (center_margin g)

theorem marker_packet (g : Geometry m H r u δ) (A : Finset Site) :
    Packet H (A.image (marker m)) where
  connected := by
    intro X hX
    obtain ⟨y,_,rfl⟩ := mem_image.mp hX
    exact singleton_connected g.positive.le _
  apart := by
    intro X hX Y hY hne a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    obtain ⟨y,_,rfl⟩ := mem_image.mp hY
    obtain rfl := mem_singleton.mp hb
    refine marker_apart g (singleton_connected g.positive.le _) ?_ ha
    rw [← marker,marker_title]
    exact fun h => hne (congrArg (marker m) (mem_singleton.mp h).symm)

theorem marker_output (m : ℕ) (A : Finset Site) :
    output m (A.image (marker m)) = A := by
  ext y
  simp [output,marker_title]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
