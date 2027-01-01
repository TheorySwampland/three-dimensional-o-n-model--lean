module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Map
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Use a nonempty finite shell outside each block. The origin is the harmless outside label when the block itself is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell

open Finset Network Acceleration
open Recovery.Letter.Restart.Symmetry (Space site site_add site_box)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {X Y : Finset Site} {x y : Site}

def shell (X : Finset Site) : Finset Site :=
  if X.Nonempty then (X.biUnion fun x => (box 1).image (x + ·)) \ X else {0}

theorem mem (hx : X.Nonempty) :
    y ∈ shell X ↔ (∃ x ∈ X, ∃ i ∈ box 1, x + i = y) ∧ y ∉ X := by
  rw [shell,ite_eq_left hx,mem_sdiff]
  simp only [mem_biUnion,mem_image]

theorem outside (h : y ∈ shell X) : y ∉ X := by
  by_cases hx : X.Nonempty
  · exact ((mem hx).mp h).2
  exact fun hy => hx ⟨y,hy⟩

theorem nonempty (X : Finset Site) : (shell X).Nonempty := by
  by_cases hx : X.Nonempty
  · obtain ⟨z,hz,hmax⟩ := exists_max_image X (fun z => z 0) hx
    have h₁ : (1 : Site) ∈ box 1 := by
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
      intro k
      norm_num
    refine ⟨z+1,(mem hx).mpr ⟨⟨z,hz,1,h₁,rfl⟩,?_⟩⟩
    intro h
    have hs := hmax _ h
    change z 0 + 1 ≤ z 0 at hs
    omega
  rw [shell,ite_eq_right hx]
  exact singleton_nonempty _

theorem weight (X : Finset Site) : 0 < ((shell X).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (nonempty X))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell
end
