module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A magnetic record bounds the density envelope at earlier radii.
Slow growth of the saved loss then bounds the shell duration in units
of the current parent, uniformly in the number of dyadic steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold Qualification
open NonGaussian.Long.Layer (Fast unit unit_pos)
open NonGaussian.Relative (duration duration_pos)

variable {ν : State} {η ε : ℝ}

/-- Interpolate the record and sliding estimates with mass monotonicity.
The resulting bound has slope equal to the distance of the tilt from three. -/
private theorem inner_density {d K : ℝ} {m v : ℕ} (hm : Monotone (mass ν))
    (hg : Budget.Growth (mass ν) K) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hv : IsRecord (mass ν) 1 v) (hmv : m ≤ v) :
    smooth (density ν) (3-d) m ≤ density ν m + d * ((v : ℝ) - m + K) := by
  refine smooth_le_iff.mpr fun i hi => ?_
  have hu : mass ν i - mass ν m + ((m : ℝ) - i) ≤ (v : ℝ) - m + K := by
    linarith only [hv i (hi.trans hmv), hg hmv]
  unfold density
  linarith only [mul_le_mul_of_nonneg_left hu hd,
    mul_le_mul_of_nonneg_left (hm hi) (sub_nonneg.mpr hd')]

private theorem clock_difference (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (v t : ℕ) :
    Real.logb 2 (duration ν ρ (v-t)) - Real.logb 2 (unit ν v t) =
      smooth (charge ν) ρ (v-t) - density ν (v-t) + (density ν v - charge ν v) := by
  have ha := amplitude_pos hν (2^v)
  have hx := boxSum_pos hν (2^(v-t))
  have hp : 0 < ((2:ℝ)^v)^3 * amplitude ν (2^v) := by positivity
  rw [duration, Real.logb_mul (by positivity) (NearLeg.width_pos hν _ _).ne',
    NearLeg.width, ← smooth_charge hν, unit, Real.logb_div (mul_pos hp hx).ne' (boxSum_pos hν _).ne',
    Real.logb_mul hp.ne' hx.ne', Real.logb_mul (by positivity) ha.ne',
    Real.logb_pow 2 _ 3, Real.logb_pow 2 _ 3, logb_two_pow, logb_two_pow]
  unfold density charge mass dyadicLog
  push_cast
  ring

theorem fast (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hη' : η < 1/8)
    (he : 0 < ε) :
    ∃ ρ τ U : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ 0 < τ ∧ 0 < U ∧ ∀ k v : ℕ, k ≤ v →
      Long.Profile.Selected ν η v → Slow (saved ν ρ) τ v → Fast ν ρ U ε k v := by
  let d := min (η/2) (ε/8)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdη : d ≤ η/2 := min_le_left ..
  have hdε : d ≤ ε/8 := min_le_right ..
  have hd' : d ≤ 1 := by linarith only [hdη, hη']
  have hr : 0 ≤ 3-d := by linarith only [hd']
  have hr' : 3-d < 3 := by linarith only [hd]
  have hp : 1 < 1+η := by linarith only [hη]
  obtain ⟨C,_,hc⟩ := History.compare hν hp hr hr' (by linarith only [hdη, hη])
  obtain ⟨D,_,hs⟩ := saved_le hν hr hr'
  let K := Real.logb 2 Critical.slidingConstant
  have hb : Monotone (mass ν) ∧ Budget.Growth (mass ν) K := dyadic_bounds (state_of_free hν)
  refine ⟨3-d, d, (2:ℝ)^(C+D+d*K), hr, hr', hd, by positivity, ?_⟩
  intro k v hkv hsel hslow t ht
  have hv : IsRecord (mass ν) (1+η) v := hsel
  have hm := Nat.sub_le v t
  have hu := inner_density hb.1 hb.2 hd.le hd' (hv.of_le hp.le) hm
  have hi := hs (v-t)
  rw [loss] at hi
  have hl : 2*d*((v:ℝ) - ↑(v-t)) ≤ ε*k := by
    rw [Nat.cast_sub (ht.trans hkv), sub_sub_cancel]
    exact mul_le_mul (by linarith only [hdε, he]) (Nat.cast_le.mpr ht) (by positivity) he.le
  apply (Real.logb_le_logb one_lt_two (duration_pos hν _ _)
    (mul_pos (by positivity) (unit_pos hν _ _))).mp
  rw [Real.logb_mul (by positivity) (unit_pos hν _ _).ne', ← sub_le_iff_le_add,
    clock_difference hν, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
  linarith only [hu, hi, hl, hslow _ hm, (abs_le.mp (hc v hv)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
