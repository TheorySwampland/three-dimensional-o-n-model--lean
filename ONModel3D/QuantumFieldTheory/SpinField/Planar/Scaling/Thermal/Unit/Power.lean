module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Cluster
import UniqueCFT.Analysis.DyadicDecay

/-! The first line of xy-cft/temperature/unit.md (3). For the lower
bound on the bond, interpolate by rounding up. For the upper bound,
round down. In each case antitonicity preserves the one-step inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open Critical Filter MeasureTheory
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {d : ℝ}

private theorem lower_tail (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d)
    {N : ℕ} (hstep : ∀ n ≥ N, 2 ^ (-d) * p ν n ≤ p ν (2*n))
    {r R : ℕ} (hr : 0 < r) (hN : N ≤ r) (hrR : r ≤ R) :
    2 ^ (-d) * ((r : ℝ) / R) ^ d * p ν r ≤ p ν R := by
  let B (x : ℝ) := p ν ⌈x⌉₊
  have hB (x : ℝ) (hx : N ≤ x) : 2 ^ (-d) * B x ≤ B (2*x) := by
    have hn : N ≤ ⌈x⌉₊ := Nat.cast_le.mp (hx.trans (Nat.le_ceil x))
    refine (hstep _ hn).trans (p_antitone hν ?_)
    rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_two]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two
  have h0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hR := h0.trans_le (Nat.cast_le.mpr hrR)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div h0).mpr (Nat.cast_le.mpr hrR))
    (one_lt_two (α := ℝ))
  have hi := UniqueCFT.Dyadic.iterate (by positivity) hB h0.le (Nat.cast_le.mpr hN) (j+1)
  have hu : R ≤ ⌈(2:ℝ)^(j+1) * r⌉₊ :=
    Nat.cast_le.mp (((div_lt_iff₀ h0).mp hj').le.trans (Nat.le_ceil _))
  have hpow : 2 ^ (-d) * ((r : ℝ) / R) ^ d ≤ ((2 : ℝ) ^ (-d)) ^ (j+1) := by
    rw [Real.rpow_pow_comm zero_le_two, pow_succ', Real.mul_rpow zero_le_two (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hd.le
    rw [← inv_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hj
  simp only [B, Nat.ceil_natCast] at hi
  exact (mul_le_mul_of_nonneg_right hpow (p_nonneg ν r)).trans (hi.trans (p_antitone hν hu))

/-- A power with a fixed positive constant holds even when the two
radii straddle the first valid doubling step. -/
theorem OnClusters.lower_power (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : ∀ e ∈ s, e < 11/4) :
    ∃ d c : ℝ, 1 < d ∧ d < 11/4 ∧ 0 < c ∧
      ∀ r R : ℕ, 0 < r → r ≤ R → c * ((r : ℝ) / R) ^ d * p ν r ≤ p ν R := by
  obtain ⟨d,hd,hd',hstep⟩ := h.lower_step hν hS hf hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and hstep)
  have hN0 := (hN N le_rfl).1
  have hp := p_pos hν N
  have hd0 := zero_lt_one.trans hd
  have ht {r R : ℕ} (hr : 0 < r) (hn : N ≤ r) (hrR : r ≤ R) :=
    lower_tail hν hd0 (N := N) (fun n hn' => (hN n hn').2) hr hn hrR
  refine ⟨d, 2 ^ (-d) * p ν N, hd, hd', by positivity, fun r R hr hrR => ?_⟩
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr (hr.trans_le hrR)
  have hpr := p_nonneg ν r
  rcases le_total N r with hn | hn
  · refine le_trans ?_ (ht hr hn hrR)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (p_le_one hν _))
        (by positivity)) hpr
  have h₁ := mul_le_of_le_one_right (by positivity :
    0 ≤ 2 ^ (-d) * p ν N * ((r : ℝ) / R) ^ d) (p_le_one hν r)
  refine h₁.trans ?_
  rcases le_total N R with hnR | hnR
  · rw [mul_right_comm]
    refine le_trans ?_ (ht hN0 le_rfl hnR)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hR.le) hd0.le) (by positivity)) hp.le
  · refine le_trans ?_ (p_antitone hν hnR)
    exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by positivity)
      ((div_le_one hR).mpr (Nat.cast_le.mpr hrR)) hd0.le)).trans
      (mul_le_of_le_one_left hp.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.mpr hd0.le)))

theorem OnClusters.upper_power (h : OnClusters ν S f s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : ∀ e ∈ s, 1 < e) (hd : 1 < d) :
    ∃ b C : ℝ, 1 < b ∧ b < d ∧ 0 < C ∧
      ∀ r R : ℕ, 0 < r → r ≤ R → p ν R ≤ C * ((r : ℝ) / R) ^ b * p ν r := by
  obtain ⟨a,ha,hstep⟩ := h.upper_step hν hS hf hs
  let B (x : ℝ) := p ν ⌊x⌋₊
  have hB : Antitone B := fun _ _ hxy => p_antitone hν (Nat.floor_mono hxy)
  have hθ : 2 * (2 : ℝ) ^ (-a) < 1 := by
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_lt_one (by positivity)]
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two ha
  have hs' : ∀ᶠ x : ℝ in atTop, 1 * B x ≤ B x ∧ B x ≤ 1 * B x ∧
      2 * B (2*x) ≤ 2 * 2 ^ (-a) * B x := by
    filter_upwards [tendsto_nat_floor_atTop.eventually hstep, eventually_ge_atTop 0] with x hx hx'
    simp only [one_mul, le_refl, true_and, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((p_antitone hν ?_).trans hx) zero_le_two
    rw [Nat.le_floor_iff (by positivity), Nat.cast_mul, Nat.cast_two]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx') zero_le_two
  obtain ⟨b,C,hb,hbd,hC,hpow⟩ := UniqueCFT.Dyadic.upper_power_of_contraction hB
    (fun _ _ => p_nonneg ν _) zero_lt_one hθ hd hs'
  refine ⟨b,C,hb,hbd,hC,fun r R hr hrR => ?_⟩
  simpa only [B, Nat.floor_natCast] using hpow r R
    (by exact_mod_cast hr) (Nat.cast_le.mpr hrR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
