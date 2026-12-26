module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shift

/-! A lower bound along frequent records makes each fixed-gap limit
positive. Its logarithm gives a common reference for the upper bound
at every index and the lower bound at records. The error is independent
of the gap, even though the convergence thresholds may vary with it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap

open NonGaussian Scaling Scaling.Collision Split Triple Filter
open Fusion (Slope)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {ρ : Slope} {H : ℝ}

private theorem limit_pos (h : Magnetic ν S z μ Δ)
    (hr : ∃ᶠ i : ℕ in atTop, Record ρ ν H i) {m : ℕ} {a : ℕ → ℝ} {c p : ℝ}
    (hc : 0 < c) (ha : Tendsto a atTop (𝓝 p))
    (hb : ∀ᶠ i : ℕ in atTop, Record ρ ν H i → c * (rate ν (i+m) / rate ν i)^2 ≤ a i) :
    0 < p := by
  obtain ⟨D,hD,hs⟩ := Split.shift h m
  have hD' := zero_lt_one.trans_le hD
  by_contra! hp
  have ht := ha.eventually_lt_const (hp.trans_lt (show 0 < c * (1/D)^2 by positivity))
  obtain ⟨i,hi,hl,hu⟩ := (hr.and_eventually (hb.and ht)).exists
  have hd : 1/D ≤ rate ν (i+m) / rate ν i := by
    rw [div_le_div_iff₀ hD' (rate_pos h.free i), one_mul, mul_comm]
    exact (hs i).2.2.2.1
  exact hu.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
    hc.le).trans (hl hi))

private theorem log_ratio (hν : IsFreeBoundaryState betaChi ν) (i j : ℕ) :
    Real.logb 2 ((rate ν j / rate ν i)^2) = -2 * (Log.excess ν j - Log.excess ν i) := by
  rw [Real.logb_pow, Nat.cast_two, Real.logb_div (rate_pos hν j).ne' (rate_pos hν i).ne',
    rate_log hν, rate_log hν]
  ring

theorem compare (h : Magnetic ν S z μ Δ) (hr : ∃ᶠ i : ℕ in atTop, Record ρ ν H i)
    (ht : Test ν ρ H) : Compare ν ρ H := by
  obtain ⟨c,C,M,hc,hC,hw⟩ := ht
  refine ⟨(1 + |Real.logb 2 c| + |Real.logb 2 C|) / 2,M,by positivity,fun m hm => ?_⟩
  obtain ⟨a,p,ha,hb⟩ := hw m hm
  have hp := limit_pos h hr (m := m) hc ha (hb.mono fun _ hi => hi.2)
  refine ⟨-Real.logb 2 p / 2, ?_⟩
  filter_upwards [hb, ha.eventually_const_lt (half_lt_self hp),
    ha.eventually_lt_const (by linarith only [hp] : p < 2*p)] with i hi hl hu
  have hq := sq_pos_of_pos (div_pos (rate_pos h.free (i+m)) (rate_pos h.free i))
  constructor
  · have ht := Real.logb_le_logb_of_le one_lt_two (half_pos hp) (hl.le.trans hi.1)
    rw [Real.logb_div hp.ne' two_ne_zero, Real.logb_self_eq_one one_lt_two,
      Real.logb_mul hC.ne' hq.ne', log_ratio h.free] at ht
    linarith only [ht, le_abs_self (Real.logb 2 C), abs_nonneg (Real.logb 2 c)]
  · intro hi'
    have ht := Real.logb_le_logb_of_le one_lt_two (mul_pos hc hq) ((hi.2 hi').trans hu.le)
    rw [Real.logb_mul hc.ne' hq.ne', log_ratio h.free, Real.logb_mul two_ne_zero hp.ne',
      Real.logb_self_eq_one one_lt_two] at ht
    linarith only [ht, neg_le_abs (Real.logb 2 c), abs_nonneg (Real.logb 2 C)]

theorem profile (h : Magnetic ν S z μ Δ) (hr : Complete ν ρ H) (ht : Test ν ρ H) :
    Log.Profile (Log.excess ν) := by
  obtain ⟨C,M,hC,hw⟩ := compare h (Eventually.of_forall hr).frequently ht
  refine ⟨C,M,hC,fun m hm => ?_⟩
  obtain ⟨s,hs⟩ := hw m hm
  refine ⟨s,hs.mono fun i hi => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hi.2 (hr i)]
  · linarith only [hi.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap
