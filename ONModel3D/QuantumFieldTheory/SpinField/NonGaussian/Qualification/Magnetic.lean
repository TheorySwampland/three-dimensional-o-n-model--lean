module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Jump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recovery of the magnetic axial lower bound from upper bounds at
the inner dyadic radii. A tilted maximum of the susceptibility replaces
the sum over shells. The radius maximizing the smaller tilt must remain
within a fixed factor of the terminal radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Budget MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p ρ A : ℝ}

theorem log_density (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    Real.logb 2 (boxDensity ν (2^i)) = dyadicLog (boxSum ν) i - 3 * i := by
  rw [boxDensity_dyadic, Real.logb_div (boxSum_pos hν _).ne' (by positivity), logb_two_pow,
    Nat.cast_mul, Nat.cast_ofNat, dyadicLog]

/-- Include the unit radius in the magnetic comparison, so the tilted
maximum is free to land at the very beginning of the history. -/
theorem lower_at_record (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, IsRecord (dyadicLog (boxSum ν)) p i →
      c * boxDensity ν (2^i) ≤ axial ν (L * 2^i) := by
  obtain ⟨c, hc, h⟩ := axial_lower_good hν hp L
  let d := axial ν (L * 2^0) / boxDensity ν (2^0)
  have hd : 0 < d := div_pos (axial_pos hν _) (boxDensity_pos hν (by decide))
  refine ⟨min c d, lt_min hc hd, fun i hi => ?_⟩
  have hx := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^i)
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact (le_div_iff₀ hx).mp (min_le_right c d)
  · exact (mul_le_mul_of_nonneg_right (min_le_left c d) hx.le).trans
      (h i (ArmLoss.good_of_record hi hpos le_rfl))

/-- The last bound in `residence-power.md`, at dyadic radii, follows
by maximizing X_s/s^(3-ρ) up to each requested radius. Only at that
maximizer do we need a lower bound on the magnetic axis. -/
theorem mass_decay (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ < 3) (hA : 0 < A) :
    ∃ D : ℝ, ∀ v : ℕ, (∀ i ≤ v,
      axial ν (2^i) ≤ A * ((2 : ℝ)^v / 2^i)^ρ * boxDensity ν (2^v)) →
      ∀ j ≤ v, dyadicLog (boxSum ν) j - dyadicLog (boxSum ν) v ≤
        D - (3 - ρ) * ((v : ℝ) - j) := by
  obtain ⟨c, hc, h⟩ := lower_at_record hν (sub_pos.mpr hρ) 1
  refine ⟨Real.logb 2 A - Real.logb 2 c, fun v hv j hj => ?_⟩
  obtain ⟨i, _, hi, hr, he⟩ :=
    (record_zero (dyadicLog (boxSum ν)) (3 - ρ)).select (Nat.zero_le j)
  have hl := h i hr
  rw [one_mul] at hl
  have hD (k : ℕ) := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^k)
  have ht := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hc (hD i))
    (hl.trans (hv i (hi.trans hj)))
  rw [Real.logb_mul hc.ne' (hD i).ne', Real.logb_mul (by positivity) (hD v).ne',
    Real.logb_mul hA.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) (by positivity), logb_two_pow, logb_two_pow,
    log_density hν, log_density hν] at ht
  linarith only [ht, he]

/-- For a positive decay exponent p, an ordinary record at slope
p/2 occurs within a bounded number of dyadic scales of the endpoint.
The constant is allowed to depend on the fixed multiple L. -/
theorem axial_of_decay (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hp' : p ≤ 3)
    (D : ℝ) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ℕ, (∀ j ≤ v,
      dyadicLog (boxSum ν) j - dyadicLog (boxSum ν) v ≤ D - p * ((v : ℝ) - j)) →
      boxSum ν (2^v) ≤ K * ((2 : ℝ)^v)^3 * axial ν (L * 2^v) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (D / (p/2))
  obtain ⟨c, hc, hl⟩ := lower_at_record hν (half_pos hp) (L * 2^k)
  refine ⟨1 / c, by positivity, fun v hv => ?_⟩
  obtain ⟨i, _, hi, hr, he⟩ :=
    (record_zero (dyadicLog (boxSum ν)) (p/2)).select (Nat.zero_le v)
  have hclose : v ≤ k + i := by
    have hg : (v : ℝ) - i ≤ k := by
      apply le_of_mul_le_mul_left _ (half_pos hp)
      exact le_trans (by linarith only [he, hv i hi]) ((div_lt_iff₀' (half_pos hp)).mp hk).le
    exact_mod_cast (sub_le_iff_le_add.mp hg)
  have hd : boxDensity ν (2^v) ≤ boxDensity ν (2^i) := by
    apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (boxDensity_pos hν (by positivity)) (boxDensity_pos hν (by positivity))).mp
    rw [log_density hν, log_density hν]
    have hi' : (i : ℝ) ≤ v := by exact_mod_cast hi
    linarith only [he, mul_nonneg (show 0 ≤ 3 - p/2 by linarith only [hp'])
      (sub_nonneg.mpr hi')]
  have hm : L * 2^v ≤ L * 2^k * 2^i := by
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) hclose)
  have hu := ((mul_le_mul_of_nonneg_left hd hc.le).trans (hl i hr)).trans (axial_antitone hν hm)
  rw [boxDensity, Nat.cast_pow, Nat.cast_two, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hu
  apply le_of_mul_le_mul_left _ hc
  exact hu.trans_eq (by field_simp)

theorem axial_of_inner_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hρ' : ρ < 3) (hA : 0 < A) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ℕ, (∀ i ≤ v,
      axial ν (2^i) ≤ A * ((2 : ℝ)^v / 2^i)^ρ * boxDensity ν (2^v)) →
      boxSum ν (2^v) ≤ K * ((2 : ℝ)^v)^3 * axial ν (L * 2^v) := by
  obtain ⟨D, hd⟩ := mass_decay hν hρ' hA
  obtain ⟨K, hk, h⟩ := axial_of_decay hν (sub_pos.mpr hρ') (sub_le_self _ hρ) D L
  exact ⟨K, hk, fun v hv => h v (hd v hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
