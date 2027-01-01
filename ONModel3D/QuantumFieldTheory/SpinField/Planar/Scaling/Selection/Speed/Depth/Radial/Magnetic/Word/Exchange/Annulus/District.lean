module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Setup
import Mathlib.Tactic.Positivity

/-! The support of a ring separates an inner district from its exterior, including after lifting the ring by one block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

open StatisticalMechanics (move)
open Selection.Return.Local.Digit.Hole (ancestor_index ancestor_add radius_extent)

namespace Annulus

def district (m t : ℕ) (u : Site) (H : ℕ) :=
  StatisticalMechanics.move (center 0 (extent m t) u) (box (combine H (extent m t)))

theorem mem : x ∈ district m t u H ↔ ancestor m (t+1) x - u ∈ box H := by
  rw [district,ancestor_index,radius_extent,mem_box_norm,← Block.mem_move_box,
    ← Block.mem_ball]
  rfl

theorem raised_mem : x ∈ district m (t+1) u H ↔ ancestor m 1 x ∈ district m t u H := by
  rw [mem,mem,ancestor_add]

theorem original : district m (stop m g H a.2.1) (centerAt m g H a) t =
    Survey.district m g H a t := by
  rw [district,center,zero_add]
  rfl

theorem supports (hc : Meet.Mixing.Interior K) (hx : x ∈ inputs K (ring u H) t) :
    x ∈ district m t u H ∧ x ∉ district m t u (H/2) := by
  rw [mem,mem]
  exact (Survey.ring_mem ..).mp (Survey.inputs_ancestor hc hx)

theorem position (z : Position m j d p) (h : district m t u H ⊆ inner m j d p) :
    ‖u‖ ≤ exp (B*(j:ℝ)) := by
  have hv : center 0 (extent m t) u ∈ district m t u H :=
    (Block.mem_move_box _ _ _).mpr (by rw [sub_self,norm_zero]; positivity)
  have hu := (mem_box_norm.mp (z.window (Expense.Position.narrow (h hv)))).trans
    (Layout.extent_le m 1 z.positive)
  have he := Block.center_dist 0 (extent m t) u 0
  rw [show center 0 (extent m t) 0 = 0 by simp [center],dist_zero_right,sub_zero] at he
  exact (le_mul_of_one_le_left (norm_nonneg _)
    (Nat.one_le_cast.mpr (width_pos _))).trans (he.ge.trans hu)

theorem depth_le (m : ℕ) {j : ℕ} : j ≤ budget m 1*j :=
  Nat.le_mul_of_pos_left _ (by unfold budget; omega)

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
