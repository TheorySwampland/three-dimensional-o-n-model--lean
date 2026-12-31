module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Disturb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sixth-power multiplier transports the local contact weight to the whole plane. The same compact chart is fixed as the amplitude tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem move_weight (hη : η ∈ Ioc (0:ℝ) 1) {r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hs : z ≤ 2) (hzr : z ≤ r) (hl : min r 1/2 ≤ z) :
    (z/r)^6 * shape η z ≤ 2^12 * contactWeight η r := by
  have hp : 0 < min r 1 := lt_min hr one_pos
  have hw : shape η z ≤ 2^6 * shape η (min r 1) := by
    rw [shape]
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (by norm_num) (shape_ge ..)
    rw [shape_small hη.2 ⟨hp,min_le_right ..⟩]
    refine (rpow_le_rpow_of_nonpos (half_pos hp) hl
      (by linarith only [hη.2] : η-5 ≤ 0)).trans ?_
    rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,
      ← rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hp.le _)
    rw [← rpow_ofNat]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη.1])
  by_cases h : r ≤ 1
  · rw [contactWeight,ite_eq_left h]
    rw [min_eq_left h,shape_small hη.2 ⟨hr,h⟩] at hw
    refine (mul_le_of_le_one_left (zero_le_one.trans (shape_ge ..))
      (pow_le_one₀ (by positivity) ((div_le_one hr).mpr hzr) (n := 6))).trans ?_
    exact hw.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [min_eq_right (le_of_not_ge h),shape_large hη.2 (le_refl 1),mul_one] at hw
  rw [contactWeight,ite_eq_right h,div_pow,div_mul_eq_mul_div,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
  refine (mul_le_mul (pow_le_pow_left₀ hz.le hs 6) hw
    (zero_le_one.trans (shape_ge ..)) (by positivity)).trans ?_
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
