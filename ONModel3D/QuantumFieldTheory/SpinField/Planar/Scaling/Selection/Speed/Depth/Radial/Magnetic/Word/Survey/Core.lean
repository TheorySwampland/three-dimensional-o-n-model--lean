module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.District

/-! Choose the true wall around the marked letter itself. At a
quarter of the total width this wall lies within the unobserved
central half despite rounding at the ancestor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

open Selection.Return.Local.Digit.Hole (ancestor_index)
open Recovery.Layer.Band.Tree (index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (index ball)
open MeasureTheory NonGaussian
open StatisticalMechanics (mem_move)
variable {a : Signal.Mark} {x : Site}

def core (m g H : ℕ) (a : Signal.Mark) := H / 4 * width (blocks m g H a)

def span (m g H : ℕ) (a : Signal.Mark) (L : ℕ) := combine (core m g H a) L

theorem core_field (hx : x ∈ StatisticalMechanics.move a.1 (box (core m g H a))) :
    x ∈ district m g H a (H/2) := by
  apply district_mem.mpr
  apply mem_box_norm.mpr
  refine (norm_sub_le_norm_sub_add_norm_sub _ a.1 _).trans ?_
  have h₁ := (Block.mem_move_box _ _ _).mp hx
  have h₂ := mem_box_norm.mp (hub_close (m := m) (g := g) (H := H) a)
  have h₃ : core m g H a + blocks m g H a ≤ combine (H/2) (blocks m g H a) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : H/4 ≤ H/2)) _
  exact (add_le_add h₁ h₂).trans (by exact_mod_cast h₃)

theorem district_ancestor {h : ℕ} :
    x ∈ district m g H a h ↔
      ancestor m (stop m g H a.2.1 + 1) x ∈
        StatisticalMechanics.move (ancestor m (stop m g H a.2.1 + 1) a.1) (box h) := by
  let r := blocks m g H a
  let z := ancestor m (stop m g H a.2.1 + 1) a.1
  rw [ancestor_index m _ x,radius_extent,← Block.mem_ball]
  change x ∈ StatisticalMechanics.move (width r • z) (box (combine h r)) ↔ x ∈ ball 0 r z h
  rw [Block.ball,center,zero_add]
  rfl

theorem inner_clear (hc : Meet.Mixing.Interior K)
    (hx : x ∈ Meet.Erase.inputs K (Y a).2 (Y a).1) : x ∉ district m g H a (H/2) := by
  intro hy
  have hs := inputs_ancestor hc hx
  have ht := district_ancestor.mp hy
  exact ((ring_mem _ _ _).mp hs).2 (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
