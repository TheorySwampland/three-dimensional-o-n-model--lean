module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At each inward return, the square of the change of unit equals
the axial covariance. Sliding bounds it below by a fixed multiple
of the dyadic magnification. Monotonicity fills the intervening radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian Threshold
open Critical (slidingConstant slidingConstant_pos)
open Harmonic.Magnetic (mesh)
open Harmonic.Spatial (unit unit_pos)
open Scaling.FirstZero.Orbit (Cycle list_scale_down_on)
open scoped Topology

variable {ν : History.State}

private theorem density_bound (hν : IsFreeBoundaryState betaChi ν) {m n : ℕ} (hm : m ≤ n) :
    (2:ℝ)^m * boxDensity ν (2^n) ≤ slidingConstant * boxDensity ν (2^(n-m)) := by
  have h := NearLeg.box_multiple hν (by positivity : 0 < (2:ℕ)^(n-m))
    (by positivity : 0 < (2:ℕ)^m)
  have he : (2:ℕ)^n = 2^m * 2^(n-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  rw [boxDensity, boxDensity, he]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity))
    (by positivity)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
  field_simp

private theorem ratio_lower {u v x y C R : ℝ} (hv : 0 < v) (hc : 0 < C) (hr : 0 ≤ R)
    (hl : C⁻¹ ≤ u^2 * x) (hu : v^2 * y ≤ C) (hs : R*x ≤ slidingConstant*y) :
    R / (slidingConstant*C^2) ≤ (u/v)^2 := by
  have hp := slidingConstant_pos
  have h : R * C⁻¹ * v^2 ≤ slidingConstant * C * u^2 := calc
    _ ≤ R * (u^2*x) * v^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hr) (sq_nonneg _)
    _ = R*x * (u^2 * v^2) := by ring
    _ ≤ slidingConstant*y * (u^2 * v^2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = slidingConstant * (v^2*y) * u^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le) (sq_nonneg _)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    R * v^2 = C * (R * C⁻¹ * v^2) := by field_simp
    _ ≤ C * (slidingConstant * C * u^2) := mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by ring

theorem singular (A : Sample.Family ν) {q : Cycle} (ho : Sample.Recurrent A q) :
    Tendsto (profile A q.main) (𝓝[>] 0) atTop := by
  obtain ⟨C,hC,hb⟩ := A.calibrate.bound
  have hc := zero_lt_one.trans_le hC
  have ht (n : ℕ) := hb (mesh n)
  simp only [Harmonic.Magnetic.radius] at ht
  have hp := mul_pos slidingConstant_pos (sq_pos_of_pos hc)
  refine tendsto_atTop.mpr fun b => ?_
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,hm,he⟩ := (((hpow.eventually_ge_atTop (b * (slidingConstant*C^2))).filter_mono
    q.inward.property).and ho.visits.inward).exists
  obtain ⟨c,hc',hlim⟩ := A.calibrate.down q.main m
  have heq : c^2 = profile A q.main (unit m) :=
    Sample.scale_pair A.sample (unit_pos m) (Sample.one A.calibrate (A.sample (q.down m)) he)
      (fun hi => list_scale_down_on (A.sample q.main) m hc' hlim hi)
  have hlow : (2:ℝ)^m / (slidingConstant*C^2) ≤ c^2 := by
    apply ge_of_tendsto (hlim.pow 2)
    filter_upwards [(eventually_ge_atTop m).filter_mono q.main.property] with n hn
    exact ratio_lower (A.z (mesh (n-m))).property hc (by positivity) (ht n).1 (ht (n-m)).2
      (density_bound A.calibrate.free hn)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (unit_pos m)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with t ht' hu
  exact ((le_div_iff₀ hp).mpr hm).trans
    ((hlow.trans_eq heq).trans (profile_anti A q.main ht' hu.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
