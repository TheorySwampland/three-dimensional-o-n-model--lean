module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.High
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Use one neighborhood for all compensated partial sums up to a
fixed horizon. The bounds are uniform in the horizon. -/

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

def limit := (1+X.m.gain)*‖X.m.S‖ + ‖packet X.m‖

theorem limit_nonneg : 0 ≤ limit X := by
  have hh : 0 ≤ X.m.gain := norm_nonneg _
  unfold limit
  positivity

theorem low_partial (hp : p ≤ 3) (hd : 3 < d) (hj : j ≤ n)
    (hv : ‖X.arc j v - X.m.lift j‖ ≤ (τ⁻¹)^j) (x : L) :
    τ^j * ‖X.arc j v (X.m.S x)‖ ≤ limit X * (τ^n * ‖motion X.m n x‖) := by
  have ht := mul_pos X.m.positive X.h.radius
  have hh : 0 ≤ X.m.gain := norm_nonneg _
  refine (mul_le_mul_of_nonneg_left (split X x hv) (pow_pos ht j).le).trans ?_
  unfold limit
  rw [add_mul ((1+X.m.gain)*‖X.m.S‖)]
  have he := mul_le_mul_of_nonneg_left (initial X hp hd n x)
    (show 0 ≤ (1+X.m.gain)*‖X.m.S‖ by positivity)
  have hf := mul_le_mul_of_nonneg_left (lower X hp hd hj x) (norm_nonneg (packet X.m))
  refine le_trans (le_of_eq ?_) (add_le_add he hf)
  have hi : τ^j * (τ⁻¹)^j = 1 := by rw [← mul_pow,mul_inv_cancel₀ ht.ne',one_pow]
  linear_combination (1+X.m.gain)*‖X.m.S‖*‖x‖*hi

structure Window (v : Table.Map X.F.Tone) (n : ℕ) : Prop where
  high : ∀ j ≤ n, ∀ (x : E) (b : Line V), (∀ k ≤ (0:ℤ), b k = 0) →
    X.m.Q x + coordinate X.m b = 0 → τ^j * ‖X.arc j v x + arc X j v b‖ ≤
      gain X * (‖x‖ + ‖b‖)
  low : ∀ j ≤ n, ∀ x : L,
    τ^j * ‖X.arc j v (X.m.S x)‖ ≤ limit X * (τ^n * ‖motion X.m n x‖)

theorem window (hp : p ≤ 3) (hd : 3 < d) (n : ℕ) :
    ∀ᶠ v in 𝓝 X.base, Window X v n := by
  filter_upwards [X.close n,(eventually_all_finset (range (n+1))).mpr
    (fun i _ => high X i)] with v hv hw
  refine ⟨?_,fun j hj => low_partial X hp hd hj (hv j hj)⟩
  intro j hj x b hb hq
  have ht := mul_pos X.m.positive X.h.radius
  have hv := hw j (mem_range.mpr (by omega)) x b hb hq
  refine (mul_le_mul_of_nonneg_left hv (pow_pos ht j).le).trans_eq ?_
  have hh : 0 < B := X.F.ratio.property
  have he : τ^j * (B^j)^(-d) = 1 := by
    rw [X.radius,← Real.rpow_mul_natCast hh.le,mul_comm d,
      Real.rpow_mul hh.le,Real.rpow_natCast,← Real.rpow_add (pow_pos hh j),add_neg_cancel,
      Real.rpow_zero]
  linear_combination gain X * (‖x‖+‖b‖) * he

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
