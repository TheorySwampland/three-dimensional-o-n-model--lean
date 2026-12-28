module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Sliding

/-! The magnetic lower bound uses a single terminal record and the
shell propagation for a regular state. Its cutoff is chosen before
the row. Outward comparisons use the ordinary sliding estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Filter NonGaussian
open Collision (State)
open Collision.Fusion (A B Slope)
open NonGaussian.Threshold (boxDensity axial)
open Critical (slidingConstant slidingConstant_pos)

variable {C : ℝ}

/-- The starting radius and the comparison constant are uniform
even over free rows outside the mass window. -/
theorem magnetic_lower_at (ρ : Slope) (hC : 1 ≤ C) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop, ∀ {ν : State}, Active ν →
      Charge.Regular (boxSum ν) (3-ρ.val) C (2^j) →
      ∀ x ∈ box (L * 2^j), A ν (2^j) ≤ K * twoPoint ν x := by
  obtain ⟨N,c,_,hc,h⟩ := Record.Axis.restricted_multiple (3 * L)
    (show 1 ≤ 3 - ρ.val by linarith only [ρ.property.2]) (zero_lt_one.trans_le hC)
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually_ge_atTop N]
    with j hj ν hν hr x hx
  rw [← inv_mul_le_iff₀ (inv_pos.mpr hc),inv_inv]
  refine (h hν.regular hj hr).trans (hν.magnetic_order.axis_le ?_)
  rw [Nat.mul_assoc]
  exact Charge.Cube.l1_le hx

open Bridge Qualification
open NearLeg (Control width width_pos cast_radius point_near factor factor_pos)
open Charge.Tail (radius)

variable {ν : State} {i R : ℕ}
    {ρ Z : ℝ} {x y : Site}

theorem outer_density (hν : Active ν) (hR : 0 < R)
    (hx : (R:ℝ) ≤ ‖x‖) : boxDensity ν (radius x) ≤ slidingConstant * boxDensity ν R := by
  rw [← cast_radius] at hx
  have h := Critical.sliding_of_reflection hν.regular.reflection hν.regular.symmetric
    hν.regular.nonneg hR (Nat.cast_le.mp hx)
  have hp := hν.boxSum_pos R
  have hc := slidingConstant_pos
  rw [boxDensity,boxDensity,pow_succ _ 2,pow_succ _ 2,← div_div,← div_div,← mul_div_assoc]
  exact div_le_div₀ (by positivity) h (by positivity) hx

theorem regular_pair (hν : Active ν) (hZ : 1 ≤ Z)
    (hh : ∀ i, Control ν ρ i Z) (hr : Charge.Regular (amplitude ν) (-ρ) C (2^i))
    (hx : (↑(2^i:ℕ):ℝ) ≤ ‖x‖) (hy : (↑(2^i:ℕ):ℝ) ≤ ‖y‖) :
    fourPoint ν 0 0 x y ≤ (Z * slidingConstant * C) *
      boxDensity ν (2^i) * amplitude ν (2^i) := by
  have hw : width ν ρ i ≤ C * amplitude ν (2^i) :=
    (Long.Range.dyadicWeight_le_weight ..).trans ((Long.Range.regular_iff_weight (by positivity)).mp hr)
  have hp := hν.width_pos ρ i
  have hz := zero_lt_one.trans_le hZ
  have hc := slidingConstant_pos
  have hb : 0 < boxDensity ν (2^i) := hν.A_pos (by positivity : 0 < (2:ℕ)^i)
  refine (hh i x y (by simpa using hx) (by simpa using hy)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (outer_density hν (by positivity) hy) hz.le)
    hw hp.le (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple
