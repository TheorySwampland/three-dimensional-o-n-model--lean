module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Layout
import Mathlib.Tactic.Linarith

/-! Choose the smaller support from the exact private word and retain the original room for each ordinary letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live

open Network Network.Flow
open Slot (scale)
open Precision.Chart.Child (inside slack inside_lt slack_pos word_room)

variable {κ : Type} {F : Frame κ} {m ℓ : ℕ} {u δ : ℝ}

def aperture (m : ℕ) (u δ : ℝ) := min δ (Precision.Chart.Child.slack m u)

local notation "r" => Subtype.val (scale F ℓ)

theorem radii (m : ℕ) (L : Length F u r δ) {d : ℝ} (h : d < 1/2) :
    let δ₁ := aperture m (max u d) δ
    let u₁ := r*(1/2+δ₁)
    0 < δ₁ ∧ δ₁ ≤ δ ∧ δ₁ ≤ Precision.Chart.Child.slack m (max u d) ∧
    r/2 < u₁ ∧ u₁ ≤ r*(1/2+δ) ∧ u₁ + r*Precision.Chart.Child.inside m (max u d) < r ∧
    r*(1/2+δ) + r*u ≤ r := by
  intro δ₁ u₁
  have hu : max u d < 1/2 := max_lt (by linarith only [L.edge,L.slack]) h
  have hd : 0 < δ₁ := lt_min L.slack (slack_pos m hu)
  have h₀ : δ₁ ≤ δ := min_le_left _ _
  have h₁ : δ₁ ≤ Precision.Chart.Child.slack m (max u d) := min_le_right _ _
  refine ⟨hd,h₀,h₁,?_,mul_le_mul_of_nonneg_left (add_le_add le_rfl h₀) L.positive.le,?_,?_⟩
  · unfold u₁
    linarith only [mul_pos L.positive hd]
  · rw [add_comm]
    exact word_room ℓ hu h₁
  rw [← mul_add]
  exact mul_le_of_le_one_right L.positive.le L.edge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live
end
