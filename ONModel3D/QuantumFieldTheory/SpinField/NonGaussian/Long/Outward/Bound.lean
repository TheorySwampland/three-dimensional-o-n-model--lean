module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Window

/-! Uniform estimates for both ordinary ends at a qualifying radius.
Retain the charge envelope at the actual dyadic tip distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold Bridge Qualification
open ResidencePower (shell far extent)
open NearLeg (Control width width_pos cast_radius point_near factor factor_pos)
open Critical (slidingConstant slidingConstant_pos)
open Charge.Tail (radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i j R B : ℕ}
    {ρ C Z : ℝ} {x y b : Site}

theorem outer_density (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hx : (R:ℝ) ≤ ‖x‖) : boxDensity ν (radius x) ≤ slidingConstant * boxDensity ν R := by
  rw [← cast_radius] at hx
  have h := boxSum_scale hν hR (Nat.cast_le.mp hx)
  have hp := boxSum_pos hν R
  have hc := slidingConstant_pos
  rw [boxDensity,boxDensity,pow_succ _ 2,pow_succ _ 2,← div_div,← div_div,← mul_div_assoc]
  exact div_le_div₀ (by positivity) h (by positivity) hx

theorem regular_pair (hν : IsFreeBoundaryState betaChi ν) (hZ : 1 ≤ Z)
    (hh : ∀ i, Control ν ρ i Z) (hr : Charge.Regular (amplitude ν) (-ρ) C (2^i))
    (hx : (↑(2^i:ℕ):ℝ) ≤ ‖x‖) (hy : (↑(2^i:ℕ):ℝ) ≤ ‖y‖) :
    fourPoint ν 0 0 x y ≤ (Z * slidingConstant * C) *
      boxDensity ν (2^i) * amplitude ν (2^i) := by
  have hw : width ν ρ i ≤ C * amplitude ν (2^i) :=
    (Long.Range.dyadicWeight_le_weight ..).trans ((Long.Range.regular_iff_weight (by positivity)).mp hr)
  have hp := width_pos hν ρ i
  have hz := zero_lt_one.trans_le hZ
  have hc := slidingConstant_pos
  have hb := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^i)
  refine (hh i x y (by simpa using hx) (by simpa using hy)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (outer_density hν (by positivity) hy) hz.le)
    hw hp.le (by positivity)).trans_eq (by ring)

theorem window_marks (hν : IsFreeBoundaryState betaChi ν) (hZ : 1 ≤ Z)
    (hh : ∀ i, Control ν ρ i Z) (hb : b ∈ far (B+2) (2^i)) :
    NearLeg.Input ν ρ i b (shell B (2^i))
      ((factor + Z * slidingConstant) * boxDensity ν (2^i)) := by
  have hp : 0 < (2:ℝ)^i := by positivity
  have hw := slidingConstant_pos
  have hf := factor_pos
  have hz := zero_lt_one.trans_le hZ
  have ha := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^i)
  have hm (z : Site) (h : (2:ℝ)^i ≤ 8 * ‖z‖) :
      twoPoint ν z ≤ (factor + Z * slidingConstant) * boxDensity ν (2^i) :=
    (point_near hν (by positivity) (by simpa using h : (↑(2^i:ℕ):ℝ) ≤ 8*‖z‖)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le)
  have h₀ : (2:ℝ)^i ≤ ‖b‖ := by simpa using (mem_ring.mp (sink_mem hb)).1
  have hd (x) (hx : x ∈ shell B (2^i)) : (2:ℝ)^i ≤ ‖b-x‖ := by
    simpa using (mem_ring.mp (sink_sub_mem hb hx)).1
  refine ⟨by positivity,(norm_pos_iff.mp (hp.trans_le h₀)).symm,
    hm b (by linarith only [h₀,hp]),fun x hx => hm _ (by linarith only [hd x hx,hp]),?_,?_,?_,?_⟩
  · intro x hx
    have he : (2:ℝ)^i ≤ ‖x‖ := by simpa using (mem_ring.mp (shell_mem hx)).1
    rw [dist_zero_left]
    linarith only [he,hp]
  · intro x hx
    rw [dist_eq_norm]
    linarith only [hd x hx,hp]
  · intro j hj x hx t
    apply hm
    have ht := dist_triangle b (NearLeg.Mirror.tip (2^j) t x) x
    rw [NearLeg.Mirror.tip_dist,Nat.cast_pow,Nat.cast_two,dist_eq_norm,dist_eq_norm] at ht
    have hu : 64*(2:ℝ)^j ≤ 2^i := by exact_mod_cast hj
    linarith only [hu,ht,hd x hx,hp]
  · intro j hj x hx t
    have hu : 64*(2:ℝ)^j ≤ 2^i := by exact_mod_cast hj
    rw [fourPoint_comm_right,NearLeg.Mirror.center hν]
    have he : (2:ℝ)^j ≤ ‖NearLeg.Mirror.tip (2^j) t x-x‖ := by
      rw [← dist_eq_norm,NearLeg.Mirror.tip_dist,Nat.cast_pow,Nat.cast_two]
    refine (hh j _ _ he (by linarith only [hu,hd x hx,hp])).trans ?_
    rw [mul_comm (width _ _ _)]
    apply mul_le_mul_of_nonneg_right _ (width_pos hν _ _).le
    have ht := outer_density hν (by positivity : 0 < (2:ℕ)^i) (by simpa using hd x hx :
      (↑(2^i:ℕ):ℝ) ≤ ‖b-x‖)
    rw [add_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht hz.le).trans (le_add_of_nonneg_left (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
