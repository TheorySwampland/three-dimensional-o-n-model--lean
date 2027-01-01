module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the joint real and formal tolerance using only the fixed
setting. It is independent of the order, time, integer depth, arm
length, and all positions of the rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical TreeJet MeasureTheory
open Network.Flow.Mark (Book)

variable {κ : Type} [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {b : Book κ} {D A₀ C₀ q : ℝ} {a : Arm.Rate} (u : Setting ν b D A₀ C₀ q a)

def loss (D K H : ℝ) := 1 + H^2 * (2*K^2 + 2*(8*D+1)*K^2)

theorem loss_pos (hD : 1 ≤ D) (K H : ℝ) : 0 < loss D K H := by
  have := zero_le_one.trans hD
  unfold loss
  positivity

def precision := min u.γ (u.δ / ((1+16*(Fintype.card κ:ℝ)^2) * loss D u.cap u.H))

theorem precision_pos : 0 < precision u := by
  have h := loss_pos u.height u.cap u.H
  exact lt_min u.tuning.narrow.1 (div_pos u.tuning.room.1 (by positivity))

theorem precision_le : precision u ≤ u.γ := min_le_left ..

theorem precision_bound :
    (1+16*(Fintype.card κ:ℝ)^2) * (precision u * loss D u.cap u.H) ≤ u.δ := by
  have h := loss_pos u.height u.cap u.H
  rw [show ∀ x y z : ℝ, x*(y*z) = y*(x*z) from fun _ _ _ => by ring]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)

theorem precision_small :
    (Fintype.card κ:ℝ)^2 * 2 * (precision u * loss D u.cap u.H) ≤ 1/2 ∧
    16*(Fintype.card κ:ℝ)^2 * (precision u * loss D u.cap u.H) ≤ u.δ := by
  have hp := mul_pos (precision_pos u) (loss_pos u.height u.cap u.H)
  have hg := mul_nonneg (sq_nonneg (Fintype.card κ:ℝ)) hp.le
  constructor <;> linarith only [precision_bound u,hp,hg,u.tuning.room.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
