module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The true low evolution has inverse cost at most the cubic
power of the scale ratio. The single-step low spectral estimate
is used here without the slack of the renewal norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

theorem low_cost (hp : p ≤ 3) (x : U) :
    ‖X.m.i x‖ ≤ B^3 * ‖X.m.t (X.m.i x)‖ := by
  have ht : Stress.Insertion.Radial.UnitRadius B⁻¹ :=
    ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
  have hx : X.m.i x ∈ low Q Δ 3 := by
    rw [X.inclusion]
    exact Stress.Insertion.Radial.band_mono hp x.property
  have he := Stress.Insertion.Radial.band_lower X.valid.geometry.conformal
    X.valid.geometry.bounded hx ht
  rw [Real.inv_rpow X.F.ratio.property.le,Real.rpow_neg X.F.ratio.property.le,inv_inv] at he
  rw [X.dilation]
  have hv : B^(3:ℝ) = B^3 := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast B 3
  rw [hv] at he
  exact he

theorem iterate_cost (hp : p ≤ 3) (n : ℕ) (x : U) :
    ‖X.m.i x‖ ≤ (B^n)^3 * ‖(X.m.t^n) (X.m.i x)‖ := by
  have hB : 0 < B := X.F.ratio.property
  induction n with
  | zero => simp
  | succ n ih =>
    have he := low_cost X hp (motion X.m n x)
    rw [motion_read] at he
    refine ih.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
    rw [pow_succ' B n,mul_pow,pow_succ' X.m.t n,mul_apply_eq_comp]
    ring

theorem cubic (hp : p ≤ 3) {n : ℕ} {L : U ≃L[ℝ] U}
    (h : ∀ x, X.m.i (L x) = (X.m.t^n) (X.m.i x)) (x : U) :
    ‖L.symm x‖ ≤ (B^n)^3 * ‖x‖ := by
  have he := iterate_cost X hp n (L.symm x)
  rw [← h,L.apply_symm_apply,X.inclusion] at he
  exact he

theorem radius (hd : 3 < d) :
    Tendsto (fun n : ℕ => ((X.m.a*B^3)⁻¹)^n * (B^n)^3) atTop (𝓝 0) := by
  have hb : 0 < B := X.F.ratio.property
  have he : B^3 < B^d := by
    rw [← Real.rpow_natCast B 3]
    exact Real.rpow_lt_rpow_of_exponent_lt X.large (by push_cast; exact hd)
  have hv : (B^d)⁻¹ * B^3 < 1 := by
    rw [inv_mul_eq_div,div_lt_one (by positivity)]
    exact he
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hv).congr fun n => ?_
  rw [X.radius,mul_pow,← pow_mul,← pow_mul,mul_comm 3]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
