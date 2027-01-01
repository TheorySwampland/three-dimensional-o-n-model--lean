module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A causal source is determined in low coordinates by the decay of its combined response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Network.Flow.Slot Calibration.High
open Filter Acceleration
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (m : Panel h p H L)

local notation "E" => Mass F u
local notation "τ" => (m.a*γ)

open Projection.Stream (coordinate correction excess estimate)

theorem identify (hf : Shift.FiniteRead m) (x : E) (b : Line (κ → ℝ))
    (hb : ∀ j ≤ (0:ℤ), b j = 0) (C : ℝ)
    (hc : ∀ n : ℕ, ‖m.lift n x + correction m n b‖ ≤ (τ⁻¹)^n*C) :
    m.Q x + coordinate m b = 0 := by
  let y := -m.S (coordinate m b)
  have hy : m.Q y + coordinate m b = 0 := by
    rw [show y = -_ from rfl,map_neg,m.project_S,neg_add_cancel]
  let z := x - m.S (m.Q x)
  have hz : m.Q z = 0 := by unfold z; rw [map_sub,m.project_S,sub_self]
  apply detect m hf _ (C + (m.gain*‖y‖ + ‖excess m‖*‖b‖) + m.gain*‖z‖)
  intro n
  have he : m.lift n (m.S (m.Q x + coordinate m b)) =
      (m.lift n x + correction m n b) - (m.lift n y + correction m n b) - m.lift n z := by
    unfold y z
    simp only [map_add,map_neg,map_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add,mul_add,← mul_assoc _ _ ‖z‖,mul_comm _ m.gain]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hc n) (estimate m n y b hb hy)))
    (m.high n z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
