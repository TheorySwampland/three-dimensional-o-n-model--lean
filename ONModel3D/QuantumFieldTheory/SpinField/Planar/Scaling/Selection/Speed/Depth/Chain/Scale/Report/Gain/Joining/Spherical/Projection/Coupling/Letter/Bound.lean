module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Read
import Mathlib.Tactic.Positivity

/-! One finite price controls every resolution and each microscopic
coefficient. The storage factor is already included in this price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Letter

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)
open Atlas (Cell Resolution)
open Atlas.Column (Index)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c σ₀) (k : ℕ) (s : Resolution) (N : ℕ)

local notation "U" => low Q Δ p
local notation "I" => Index Q Δ p
local notation "Y" => Cell (s.width N)
local notation "Z" => Fin (s.count N)
local notation "R" => Micro.action sp p j.scale
local notation "L" => (Atlas.number (s.width N))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

def fee := 1 + ∑ a : I, ‖amount j k a‖

theorem fee_one : 1 ≤ fee j k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem fee_pos : 0 < fee j k := zero_lt_one.trans_le (fee_one j k)

theorem cost (a : I) : ‖amount j k a‖ ≤ fee j k :=
  (Finset.single_le_sum (f := fun i => ‖amount j k i‖) (fun _ _ => by positivity)
    (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

theorem read_bound (x : Y → U) (i : Z) (a : I) :
    |read j k s N x i a| ≤ fee j k * ‖x‖ := by
  rw [read_eq,← Real.norm_eq_abs]
  exact ((amount j k a).le_of_opNorm_le (cost j k a) _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (fee_pos j k).le)

theorem small (O : Atlas.Instrument s I) (x : Y → U)
    (hx : ‖x‖ ≤ O.budget / fee j k) (i : Z) (a : I) :
    |read j k s N x i a| ≤ O.budget :=
  (read_bound j k s N x i a).trans ((le_div_iff₀' (fee_pos j k)).mp hx)

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
