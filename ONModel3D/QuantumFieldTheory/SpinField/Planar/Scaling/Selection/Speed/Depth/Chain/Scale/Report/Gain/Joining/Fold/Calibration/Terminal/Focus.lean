module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Depth

/-! Apply the same translation and dilation to every paid slot and to its auxiliary centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Critical (Spacing)
open Spherical.Atlas (Space)
open Spherical.Atlas.Gap.Branch (placed)
open Shield.Lattice (axis size)
open Frozen.Native (frame center)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Frozen.Native.Anchor (focus)
open Precision.Circuit.Prune.Display (step)
open Fair (SlotIndex)

def focused (m j ℓ : ℕ) (s : Spacing) (hr : 0 < r) (v : Site) (z : Space) : Window m where
  pole := z
  origin := Shield.Lattice.axis (step m j).val v
  dilation := s.val*r
  positive := mul_pos s.property hr
  grid := ℓ
  last := j

variable {i : SlotIndex} (ℓ : ℕ) (s : Spacing) (hr : 0 < r) (v : Site) (z : Space)

theorem slot_scale (hi : i.1 ≤ j+1) :
    size m ℓ (j+1) (i.1-1+1) = (frame m j i).2.val := by
  have h₀ := Window.level_size (m := m) ℓ (Nat.sub_le j (i.1-1))
  rw [Nat.sub_sub_self (show i.1-1 ≤ j by omega)] at h₀
  exact h₀

theorem focused_position (hi : i.1 ≤ j+1) (x : Site) :
    (focused m j ℓ s hr v z).atCell (i.1-1) x =
      Spherical.Atlas.chart z ((focus m j r s v).2.val • Frozen.Native.center m j r i x +
        (focus m j r s v).1) := by
  rw [Window.atCell,placed]
  dsimp only [focused]
  rw [slot_scale ℓ hi]
  change Spherical.Atlas.chart z ((s.val*r) • ((frame m j i).2.val • embed x -
      (step m j).val • embed v)) =
      Spherical.Atlas.chart z (s.val • ((frame m j i).2.val • r • embed x) +
        -(s.val • ((step m j).val • r • embed v)))
  rw [smul_sub,mul_smul,mul_smul,smul_comm r (frame m j i).2.val,
    smul_comm r (step m j).val,sub_eq_add_neg]

theorem focused_pitch (hi : i.1 ≤ j+1) :
    (focused m j ℓ s hr v z).pitch (i.1-1) = s.val * (r*(frame m j i).2.val)/16 := by
  rw [Window.pitch]
  dsimp only [focused]
  rw [slot_scale ℓ hi,mul_assoc]

theorem focused_zero (m j : ℕ) :
    (focused m j ℓ s hr v z).pitch 0 = s.val * (r*((width m:ℝ)⁻¹)^j)/16 := by
  simpa [frame,step] using
    focused_pitch (m := m) (j := j) (i := (0,∅)) ℓ s hr v z (Nat.zero_le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
