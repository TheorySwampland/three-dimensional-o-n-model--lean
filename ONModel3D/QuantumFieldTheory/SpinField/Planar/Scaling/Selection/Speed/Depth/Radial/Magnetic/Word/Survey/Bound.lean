module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Inner

/-! Compare the physical wall radius with the same rounded pair
distance that enters the actual magnetic unit. -/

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

theorem core_size (hb : 1 < width m) (hg : 0 < g) (hh : 4 ≤ H)
    (hd : width m * (g*H) ≤ a.2.1) :
    g * core m g H a ≤ a.2.1 ∧
      a.2.1 ≤ 8 * width m * g * core m g H a := by
  obtain ⟨h₁,h₂⟩ := dimensions hb hg (by omega : 0 < H) hd
  rw [pow_succ] at h₂
  rw [← width_extent] at h₁ h₂
  let r := blocks m g H a
  constructor
  · refine le_trans ?_ h₁
    rw [core,mul_comm (H/4),mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
  refine h₂.le.trans ?_
  change width r * width m * (g*H) ≤ 8 * width m * g * (H/4 * width r)
  calc
    _ ≤ width r * width m * (g*(8*(H/4))) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem radius_size (hb : 1 < width m) (hg : 0 < g) (hh : 4 ≤ H)
    (hd : width m * (g*H) ≤ a.2.1) (L : ℕ) :
    g * span m g H a L ≤ 2 * a.2.1 * width L ∧
      a.2.1 * width L ≤ 8 * width m * g * span m g H a L := by
  obtain ⟨h₁,h₂⟩ := core_size hb hg hh hd
  have hc : 0 < core m g H a := Nat.mul_pos (by omega : 0 < H/4) (Block.width_pos _)
  have hl : L ≤ core m g H a * width L :=
    (show L ≤ width L by unfold width; omega).trans (Nat.le_mul_of_pos_left _ hc)
  unfold span combine
  constructor
  · calc
      _ ≤ g * (core m g H a * width L + core m g H a * width L) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _)
      _ = 2 * (g * core m g H a) * width L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
  exact (Nat.mul_le_mul_right _ h₂).trans (by
    rw [mul_assoc (8*width m*g)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
