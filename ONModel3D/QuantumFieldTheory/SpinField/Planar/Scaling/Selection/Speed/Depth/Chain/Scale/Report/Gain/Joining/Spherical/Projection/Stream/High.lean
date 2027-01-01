module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Analytic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same physical arc and long ratio control both the ordinary
arm and any additional stream. No analyticity assumption on the
stream is needed for the norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def gain := 1 + X.m.gain + ‖excess X.m‖

theorem gain_pos : 0 < gain X := by
  have hg : 0 ≤ X.m.gain := norm_nonneg _
  unfold gain
  positivity

theorem high (n : ℕ) : ∀ᶠ v in 𝓝 X.base, ∀ (x : E) (b : Line V),
    (∀ j ≤ (0:ℤ), b j = 0) → X.m.Q x + coordinate X.m b = 0 →
    ‖X.arc n v x + arc X n v b‖ ≤
      gain X * (X.F.ratio.val^n)^(-d) * (‖x‖ + ‖b‖) := by
  filter_upwards [X.close n,close X n] with v hv hw x b hb hq
  have hp := mul_pos X.m.positive X.h.radius
  have hu : 0 < ((τ)⁻¹)^n := pow_pos (inv_pos.mpr hp) _
  have hB : 0 < X.F.ratio.val := X.F.ratio.property
  have he : ((τ)⁻¹)^n = (X.F.ratio.val^n)^(-d) := by
    rw [X.radius,inv_pow,← Real.rpow_mul_natCast hB.le,mul_comm d,
      Real.rpow_mul hB.le,Real.rpow_natCast,Real.rpow_neg (by positivity : 0 ≤ X.F.ratio.val^n)]
  have hm := estimate X.m n x b hb hq
  have hi := (X.arc n v - X.m.lift n).le_of_opNorm_le (hv n le_rfl) x
  have hj := (arc X n v - correction X.m n).le_of_opNorm_le hw b
  rw [_root_.sub_apply] at hi hj
  have hg : 0 ≤ X.m.gain := norm_nonneg _
  calc
    _ = ‖(X.arc n v x - X.m.lift n x) + (arc X n v b - correction X.m n b) +
        (X.m.lift n x + correction X.m n b)‖ := by congr 1; abel
    _ ≤ _ := by
      rw [← he]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add hi hj)) hm).trans ?_)
      unfold gain
      linarith only [show 0 ≤ ((τ)⁻¹)^n*X.m.gain*‖b‖ by positivity,
        show 0 ≤ ((τ)⁻¹)^n*‖excess X.m‖*‖x‖ by positivity]

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
