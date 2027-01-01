module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Arm

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Signal

/-! In the marked normalization the ordinary direct arm acts
without an additional scalar. This is the normalization used
for paired slot and spherical measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring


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


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Table.Map X.F.Tone) (x : Mass X.F u) (b : Slot.Line (κ → ℝ))

theorem direct_atom (j : ℕ) (w : Local X.F u) :
    direct X j (atom X.m.a η w) =
      atom X.m.a η (armLabel X.h.fit X.h.upper X.h.lower j w) := by
  have hp := mul_pos X.m.positive X.h.radius
  rw [direct,_root_.smul_apply,advance_atom X.h X.m.positive,
    smul_smul,← mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_smul]

theorem inverse :
    ∀ᶠ v in 𝓝 X.base, ∀ t : Interpret.Stamp X.h X.m.a X.o v,
      ∀ y, (X.gram v)⁻¹ʳ y = t.D y := by
  filter_upwards [X.realizes] with v hv t
  exact (hv t).dual

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
