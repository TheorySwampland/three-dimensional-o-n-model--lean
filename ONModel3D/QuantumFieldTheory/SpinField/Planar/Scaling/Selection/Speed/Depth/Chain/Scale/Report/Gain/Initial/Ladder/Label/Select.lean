module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Label.Arm
import Mathlib.Tactic.Ring

/-! Translate the central bounds to every site in the fine cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open StatisticalMechanics Filter Critical
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Prediction (move_inside gap gap_le gap_symm gap_self)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Thermal.Dose (arm arm_antitone arm_translate)
open Recovery.Layer.Match

private theorem inner_arm {l n : ℕ} {x : Site} (hx : x ∈ box l) :
    arm betaChi (box (2*(n+1)*l)) x ≤ arm betaChi (box ((2*n+1)*l)) 0 := by
  have hg : gap 0 x ≤ l := gap_le.mpr (by rw [origin]; exact hx)
  have hi : move x (box ((2*n+1)*l)) ⊆ box (2*(n+1)*l) := by
    rw [← origin (box (2*(n+1)*l))]
    exact move_inside ((Nat.add_le_add_right hg _).trans_eq (by ring))
  rw [← arm_translate betaChi _ x]
  exact arm_antitone betaChi_pos.le hi (gap_le.mp ((gap_self x).le.trans (Nat.zero_le _)))

private theorem outer_arm {l n : ℕ} {x : Site} (hx : x ∈ box l) :
    arm betaChi (box ((2*(n+1)+1)*l)) 0 ≤ arm betaChi (box (2*(n+1)*l)) x := by
  have hg : gap x 0 ≤ l := by
    rw [gap_symm]
    exact gap_le.mpr (by rw [origin]; exact hx)
  have hi : box (2*(n+1)*l) ⊆ move x (box ((2*(n+1)+1)*l)) := by
    rw [← origin (box (2*(n+1)*l))]
    exact move_inside ((Nat.add_le_add_right hg _).trans_eq (by ring))
  rw [← arm_translate betaChi _ x]
  exact arm_antitone betaChi_pos.le hi
    (Cut.box_subset (Nat.le_mul_of_pos_left _ (by positivity)) hx)

theorem select {ν : State} {α C K A B ζ : ℝ}
    (r : Rates ν K A B) (g : Growth ν α C) (hζ : 0 < ζ) :
    ∀ᶠ q : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → ∃ n, q ≤ n ∧ n < 2*q ∧
      ∃ h : ℝ, ∀ x ∈ box l, h ≤ arm betaChi (box (2*(n+1)*l)) x ∧
        arm betaChi (box (2*(n+1)*l)) x ≤ (1+ζ)*h := by
  filter_upwards [smooth_radius r g hζ] with q hq l hl
  obtain ⟨n,hn,hn',h⟩ := hq l hl
  exact ⟨n,hn,hn',_,fun _ hx => ⟨outer_arm hx,(inner_arm hx).trans h⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
