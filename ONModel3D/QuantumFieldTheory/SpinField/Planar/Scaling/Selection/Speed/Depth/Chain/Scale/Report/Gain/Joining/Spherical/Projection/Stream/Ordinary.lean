module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Emit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ordinary emission series is summable. Subtracting its direct
arm on a low representative costs only an exponentially decaying
error after the final low inverse. -/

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

def constant := X.m.a * (B^3 * max 1 X.F.cost * exp 2)

theorem constant_pos : 0 < constant X := by
  have hp := X.m.positive
  have hb : 0 < B := X.F.ratio.property
  unfold constant
  positivity

theorem ordinary (j : ℕ) : ‖X.m.a • X.h.advance j‖ ≤ constant X * (1/4)^j := by
  refine (norm_smul_le X.m.a (X.h.advance j)).trans ?_
  rw [Real.norm_of_nonneg X.m.positive.le,constant,mul_assoc X.m.a]
  exact mul_le_mul_of_nonneg_left (X.h.advance_norm j) X.m.positive.le

theorem ordinary_sum : Summable (fun j => ‖columns X j‖) := by
  have hq := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((hq.mul_left (constant X)).mul_right ‖X.c.column η‖)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ordinary X j) (norm_nonneg _))

def feeOrdinary := ∑' j, ‖columns X j‖

theorem column_cost (n : ℕ) : ∑ j ∈ range n, ‖columns X j‖ ≤ feeOrdinary X :=
  (ordinary_sum X).sum_le_tsum _ fun _ _ => norm_nonneg _

theorem difference (n : ℕ) (x : E) :
    ‖emit X (columns X) v n (x,0) - X.arc (n+1) v x‖ ≤
      (τ⁻¹)^(n+1) * (constant X * ‖x‖) := by
  have he := recurrence X (v := v) n x 0
  rw [map_zero,add_zero] at he
  rw [he,norm_sub_rev,add_sub_cancel_right]
  have ht := mul_pos X.m.positive X.h.radius
  rw [norm_smul_of_nonneg (by positivity)]
  have hu := (ordinary X n).trans (mul_le_of_le_one_right (constant_pos X).le
    (pow_le_one₀ (by norm_num) (by norm_num)))
  exact mul_le_mul_of_nonneg_left ((X.m.a • X.h.advance n).le_of_opNorm_le hu x) (by positivity)

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
