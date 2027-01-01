module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Record the template coefficients of the finite renewal. The same
coefficients can be used in the normalized local chart and in a
spherical realization of the emitted columns. -/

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

open Acceleration Acceleration.Shift

local notation "L" => low Q Δ p
local notation "B" => X.F.ratio.val
variable {j n : ℕ} {v : Table.Map X.F.Tone}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def stage (v : W) (j : ℕ) : E × Line V →L[ℝ] E :=
  (X.arc j v).coprod (arc X j v)

def feedback (v : W) (j : ℕ) : E × Line V →L[ℝ] V :=
  ((X.gram v)⁻¹ʳ).comp
    ((evalCLM ℝ (j:ℤ)).comp (ContinuousLinearMap.snd ℝ E (Line V)) +
      (exterior X.F X.h X.o v).comp (τ^j • stage X v j))

def emit (P : ℕ → (κ → ℝ) →L[ℝ] G) (v : W) (n : ℕ) : E × Line V →L[ℝ] G :=
  (τ⁻¹)^(n+1) • ∑ j ∈ range n, (P j).comp (feedback X v (n-j))

theorem feedback_apply {v : W} (x : E) (b : Line V) :
    feedback X v j (x,b) =
      (X.gram v)⁻¹ʳ (b j + exterior X.F X.h X.o v (τ^j • (X.arc j v x + arc X j v b))) := rfl

def columns (j : ℕ) := (X.m.a • X.h.advance j).comp (X.c.column η)

theorem recurrence (n : ℕ) (x : E) (b : Line V) :
    X.arc (n+1) v x + arc X (n+1) v b =
      (τ⁻¹)^(n+1) • ((X.m.a • X.h.advance n) x) + emit X (columns X) v n (x,b) := by
  have hp := mul_pos X.m.positive X.h.radius
  rw [Supply.arc,raw,arc,emit,_root_.smul_apply,_root_.smul_apply,
    ← smul_add,step,smul_add]
  refine congrArg (((τ⁻¹)^(n+1) • ((X.m.a • X.h.advance n) x)) + ·) ?_
  rw [_root_.smul_apply,_root_.sum_apply]
  refine congrArg ((τ⁻¹)^(n+1) • ·) (sum_congr rfl fun j _ => ?_)
  rw [ContinuousLinearMap.comp_apply,columns,ContinuousLinearMap.comp_apply,feedback_apply,
    Supply.arc,raw,arc]
  simp only [_root_.smul_apply]
  rw [← smul_add,smul_smul,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_smul]

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
