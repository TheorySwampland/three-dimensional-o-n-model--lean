module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
import ONModel3D.StatisticalMechanics.Susceptibility.Accumulate.Result
import Mathlib.Tactic.FieldSimp

/-! Reciprocal summation for the six-radius estimate of the weighted
plates. The extra exponent survives the full passage from an eventual
axial bound to every integer box, including the finite initial range. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter MeasureTheory NonGaussian Threshold
open StatisticalMechanics.Susceptibility hiding boxSum
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p A : ℝ}

private theorem difference (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (h : ∀ᶠ r : ℕ in atTop, axial ν (6*r) ≤
      A * boxDensity ν r * (boxSum ν r / (r : ℝ)^p)) :
    ∀ᶠ r : ℕ in atTop, (boxSum ν (6*r))⁻¹ - (boxSum ν (6*(2*r)))⁻¹ ≤
      46656 * A / (r : ℝ)^p := by
  filter_upwards [h,eventually_ge_atTop 1] with r hg hr
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have ht := Accumulate.shell (show 1 ≤ 2*r by omega)
  rw [moment_eq hν,correlation_eq hν,Nat.cast_mul,Nat.cast_ofNat] at ht
  change boxSum ν (6*(2*r)) - boxSum ν (3*(2*r)) ≤
    5832 * (2*r : ℝ)^3 * axial ν (3*(2*r)) at ht
  rw [show 3*(2*r) = 6*r by ring] at ht
  have hu : boxSum ν r ^ 2 ≤ boxSum ν (6*r) * boxSum ν (6*(2*r)) := by
    rw [sq]
    exact mul_le_mul (boxSum_mono hν (by omega)) (boxSum_mono hν (by omega))
      (boxSum_pos hν _).le (boxSum_pos hν _).le
  rw [inv_sub_inv (boxSum_pos hν _).ne' (boxSum_pos hν _).ne',
    div_le_iff₀ (mul_pos (boxSum_pos hν _) (boxSum_pos hν _))]
  refine ht.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  exact le_of_eq (by rw [boxDensity]; field_simp; ring)

theorem lower_of_envelope (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 ≤ p) (hA : 0 < A) (h : ∀ᶠ r : ℕ in atTop, axial ν (6*r) ≤
      A * boxDensity ν r * (boxSum ν r / (r : ℝ)^p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * (R : ℝ)^p ≤ boxSum ν R := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (difference hν hA h)
  have ht : Tendsto (fun r : ℕ => 6*r) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have hu : Tendsto (fun r : ℕ => (boxSum ν (6*r))⁻¹) atTop (𝓝 0) :=
    ((boxSum_tendsto hν).comp ht).inv_tendsto_atTop
  have hC := Critical.slidingConstant_pos
  rw [← moment_eq hν]
  apply Accumulate.all_radii (zero_lt_one.trans_le hp)
    (D := 2*(46656*A) * (Critical.slidingConstant * 2^2)) (by positivity)
  rw [moment_eq hν]
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with r hm' hr
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd := Accumulate.telescope hu (by positivity : 0 < 46656*A) hp hr
    (fun n hn => hm n (hm'.trans hn))
  have hs := quadratic hν (show 1 ≤ 3*r by omega) (by omega : 3*r ≤ 6*r)
  rw [show 6*r = 2*(3*r) by ring,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (by positivity),div_le_iff₀ (boxSum_pos hν _)] at hs
  rw [← show 6*r = 2*(3*r) by ring] at hs
  rw [inv_le_iff_one_le_mul₀ (boxSum_pos hν _)] at hd ⊢
  exact hd.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

theorem shell_iff (hν : IsFreeBoundaryState betaChi ν) (hp : 1 ≤ p) :
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, axial ν (6*r) ≤
      A * boxDensity ν r * (boxSum ν r / (r : ℝ)^p)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → c * (R : ℝ)^p ≤ boxSum ν R) := by
  constructor
  · rintro ⟨A,hA,h⟩
    exact lower_of_envelope hν hp hA h
  · rintro ⟨c,hc,hl⟩
    have hC := Critical.pointDecayConstant_pos
    refine ⟨Critical.pointDecayConstant / c,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have hd := boxDensity_pos hν hr
    refine (axial_antitone hν (by omega : r ≤ 6*r)).trans
      ((axial_upper hν hr).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity : 0 < (r : ℝ)^p)).mpr (hl r hr)) (by positivity))
    exact le_of_eq (by rw [boxDensity]; field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
