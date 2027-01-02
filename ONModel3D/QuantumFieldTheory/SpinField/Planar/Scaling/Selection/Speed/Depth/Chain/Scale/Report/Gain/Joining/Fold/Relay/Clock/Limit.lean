module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Make the real error tend to zero after the polynomial radius exponent is chosen, with no positive-degree loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Filter Finset Critical TreeJet Real
open Compare (charge realCost)
open scoped Topology

variable {κ : Type} [Fintype κ] {d : Fee κ}
    {Z G L c σ β : ℝ} {r : Spacing} {j k : ℕ}

set_option maxHeartbeats 1200000

theorem limit (d : Fee κ) (c G Z : ℝ) (hσ : 0 < σ) (hβ : 0 < β) (hk : 0 < k) :
    Tendsto (price d c G Z σ β k) atTop (𝓝 0) := by
  have hp : Tendsto (fun j : ℕ => (j:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp tendsto_natCast_atTop_atTop
  have hx := (tendsto_rpow_neg_atTop hβ).comp hp
  unfold price
  simpa only [Function.comp_def,add_zero,mul_zero] using
    (hx.add (tiny hσ)).const_mul (factor d c G Z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
