module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Basic

/-! From dyadic comparisons to every integer radius. Rounding down
uses axial monotonicity for the second harmonic and monotonicity of
the ordinary box sum in the opposite direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open Filter MeasureTheory NonGaussian Threshold
open Qualification (amplitude amplitude_pos amplitude_antitone)
open Budget (dyadicLog logb_two_pow)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ C D p : ℝ}

/-- A power saving at dyadic radii extends to every positive radius.
Both the loss in the power and the change of cell volume cost only a
constant factor. -/
theorem powerBound_of_dyadic (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (hC : 0 < C)
    (hd : ∀ n : ℕ, amplitude ν (2 ^ n) ≤ C * ((2 : ℝ) ^ n) ^ (-δ) *
      (boxSum ν (2 ^ n) / ((2 : ℝ) ^ n) ^ 3)) : PowerBound ν := by
  refine ⟨δ, C * (2 : ℝ) ^ δ * 2 ^ 3, hδ, by positivity, fun R hR => ?_⟩
  let n := Nat.log 2 R
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hn : 2 ^ n ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hr : (R : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
    rw [pow_succ', ← Nat.cast_le (α := ℝ)] at hh
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_two] using hh
  have hs : ((2 : ℝ) ^ n) ^ (-δ) ≤ (2 : ℝ) ^ δ * (R : ℝ) ^ (-δ) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (R : ℝ) / 2)
      ((div_le_iff₀' two_pos).mpr hr) (neg_nonpos.mpr hδ.le)
    rwa [Real.div_rpow hp.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm] at h
  have hx := boxSum_pos hν R
  have hb : boxSum ν (2 ^ n) / ((2 : ℝ) ^ n) ^ 3 ≤
      2 ^ 3 * (boxSum ν R / (R : ℝ) ^ 3) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul (boxSum_mono hν hn) (pow_le_pow_left₀ hp.le hr 3) (by positivity)
      hx.le).trans_eq (by ring)
  refine ((amplitude_antitone hν hn).trans (hd n)).trans ?_
  have := boxSum_pos hν (2 ^ n)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) hb (by positivity)
    (by positivity)).trans_eq (by ring)

/-- An eventual logarithmic comparison suffices. Finitely many exceptional
radii only affect the multiplicative constant. -/
theorem powerBound_of_dyadic_log (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ)
    (hd : ∀ᶠ n : ℕ in atTop, dyadicLog (amplitude ν) n - (dyadicLog (boxSum ν) n - 3 * n) ≤
      D - δ * n) : PowerBound ν := by
  let v (n : ℕ) := dyadicLog (amplitude ν) n - (dyadicLog (boxSum ν) n - 3 * n) + δ * n
  have hv : ∀ᶠ n in atTop, v n ≤ D := hd.mono fun _ h => le_sub_iff_add_le.mp h
  obtain ⟨K, hK⟩ := (isBoundedUnder_of_eventually_le hv).bddAbove_range
  apply powerBound_of_dyadic hν hδ (show 0 < (2 : ℝ) ^ K by positivity)
  intro n
  have hx := boxSum_pos hν (2 ^ n)
  apply (Real.logb_le_logb one_lt_two (amplitude_pos hν _) (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow two_pos (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div hx.ne' (by positivity), Real.logb_pow 2 ((2 : ℝ) ^ n) 3,
    logb_two_pow, Nat.cast_ofNat]
  change dyadicLog (amplitude ν) n ≤ K + -δ * n + (dyadicLog (boxSum ν) n - 3 * n)
  have h : v n ≤ K := hK (Set.mem_range_self n)
  unfold v at h
  linarith only [h]

/-- An eventual upper exponent for the dyadic mass bounds every box.
Rounding up costs a single factor of two in the radius. -/
theorem boxSum_le_of_dyadic_log (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hd : ∀ᶠ n : ℕ in atTop, dyadicLog (boxSum ν) n ≤ D + p * n) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → boxSum ν R ≤ C * (R : ℝ) ^ p := by
  have hv : ∀ᶠ n : ℕ in atTop, dyadicLog (boxSum ν) n - p * n ≤ D :=
    hd.mono fun _ hn => sub_le_iff_le_add.mpr hn
  obtain ⟨K, hK⟩ := (isBoundedUnder_of_eventually_le hv).bddAbove_range
  refine ⟨(2 : ℝ) ^ (K + p), by positivity, fun R hR => ?_⟩
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [← div_le_iff₀ (by positivity)]
  apply (Real.logb_le_logb one_lt_two (div_pos (boxSum_pos hν _) (by positivity))
    (by positivity)).mp
  rw [Real.logb_rpow two_pos (by norm_num)]
  refine (Budget.logb_div_le_dyadicLog_clog (boxSum_pos hν) (boxSum_mono hν) hp hR).trans ?_
  exact add_le_add (hK (Set.mem_range_self (Nat.clog 2 R))) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
