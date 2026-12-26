module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a magnetic record the smoothed ratio agrees with the raw ratio
up to a bounded additive error. If its running maximum has small slope
back to every previous scale, the charge bound holds at a smaller tilt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold Qualification Long.Range

variable {ν : State} {p ρ : ℝ}

theorem compare (hν : IsFreeBoundaryState betaChi ν) (hp : 1 < p)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) (hgap : 4 - p < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, IsRecord (mass ν) p j →
      |saved ν ρ j - (density ν j - charge ν j)| ≤ C := by
  obtain ⟨K,hK,hreg⟩ := regular hν hp hρ hr hgap
  obtain ⟨D,hD,hs⟩ := saved_le hν hρ hr
  refine ⟨max (Real.logb 2 K) D, hD.trans (le_max_right ..), fun j hj => ?_⟩
  have hl : smooth (charge ν) ρ j ≤ Real.logb 2 K + charge ν j := by
    refine smooth_le_iff.mpr fun i hi => ?_
    have hb := regular_log (amplitude_pos hν) (zero_lt_one.trans_le hK) (hreg j hj) hi
    unfold charge
    linarith only [hb]
  have hu := hs j
  have hd : loss ν ρ j ≤ saved ν ρ j := le_peak _ le_rfl
  rw [loss, density_smooth hj (by linarith only [hgap])] at hu hd
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hd, hl, le_max_left (Real.logb 2 K) D]
  · linarith only [hu, le_smooth (charge ν) ρ j, le_max_right (Real.logb 2 K) D]

/-- For a nonpositive tilt the integer weight is already bounded by the
dyadic one, since both factors decrease with the inner radius. -/
private theorem weight_upper (hν : IsFreeBoundaryState betaChi ν) {q r : ℝ}
    (hr : 0 ≤ r) (hq : q ≤ r) (j : ℕ) :
    Long.Range.weight (amplitude ν) q (2^j) ≤ (2 : ℝ)^r * dyadicWeight (amplitude ν) q j := by
  have hw := (amplitude_pos hν _).le.trans (self_le_dyadicWeight (amplitude ν) q j)
  rcases le_total 0 q with h | h
  · exact (weight_le_dyadicWeight (amplitude_pos hν) (amplitude_antitone hν) h j).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hq) hw)
  refine le_trans ?_ (le_mul_of_one_le_left hw (Real.one_le_rpow one_le_two hr))
  refine (weight_le_iff (by positivity)).mpr fun l hl hlj => ?_
  let i := Nat.log 2 l
  have hi : 2^i ≤ l := Nat.pow_log_le_self _ hl.ne'
  have hij : i ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hi.trans hlj)
  refine le_trans ?_ (le_dyadicWeight (amplitude ν) q hij)
  rw [Nat.cast_pow, Nat.cast_two]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)) h)
    (amplitude_antitone hν hi) (amplitude_pos hν _).le (by positivity)

theorem narrow (hν : IsFreeBoundaryState betaChi ν) (hp : 1 < p)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) (hgap : 4 - p < ρ) {τ : ℝ} (ht : 0 < τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j, IsRecord (mass ν) p j →
      (∀ i ≤ j, saved ν ρ j - saved ν ρ i ≤ τ * ((j : ℝ) - i)) →
      Charge.Regular (amplitude ν) (-(3 - p + τ)) C (2^j) := by
  obtain ⟨K,hK,hcmp⟩ := History.compare hν hp hρ hr hgap
  obtain ⟨D,hD,hs⟩ := saved_le hν hρ hr
  let r := max 0 (3 - p) + τ
  have hr₀ : 0 ≤ r := add_nonneg (le_max_left ..) ht.le
  have hq : 3 - p + τ ≤ r := add_le_add_left (le_max_right ..) _
  refine ⟨(2 : ℝ)^r * (2 : ℝ)^(K + D),
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two hr₀)
      (Real.one_le_rpow one_le_two (add_nonneg hK hD)), fun j hj hv => ?_⟩
  have hl : smooth (charge ν) (3 - p + τ) j ≤ K + D + charge ν j := by
    refine smooth_le_iff.mpr fun i hi => ?_
    have hu := (smooth_anti (density ν) (show 3 - p ≤ ρ by linarith only [hgap]) i).trans
      (smooth_slide (density ν) (3 - p) hi)
    rw [density_smooth hj le_rfl] at hu
    have he := hs i
    rw [loss] at he
    linarith only [hu, he, hv i hi, (abs_le.mp (hcmp j hj)).1, le_smooth (charge ν) ρ i]
  apply (regular_iff_weight (by positivity)).mpr
  rw [mul_assoc]
  refine (weight_upper hν hr₀ hq j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hpos := (amplitude_pos hν _).trans_le (self_le_dyadicWeight (amplitude ν) (3 - p + τ) j)
  apply (Real.logb_le_logb one_lt_two hpos (mul_pos (by positivity) (amplitude_pos hν _))).mp
  rw [← smooth_charge hν, Real.logb_mul (by positivity) (amplitude_pos hν _).ne',
    Real.logb_rpow (by norm_num) (by norm_num)]
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
