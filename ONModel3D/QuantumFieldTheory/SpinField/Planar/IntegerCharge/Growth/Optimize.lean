module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two terms from the first stop at a face in foldcharge.md (2)
are balanced at an intermediate integer radius. The resulting estimate
holds on every sufficiently large outer cube, as in drift/record.md (2). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open Filter MeasureTheory NonGaussian
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R l : ℕ} {δ C : ℝ}

private theorem three_halves_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) * Real.sqrt x = x ^ 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num,
    Real.rpow_two]

/-- The box in the amplitude estimate can be smaller than the outer cube. -/
private theorem charge_cost (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (h : amplitude ν l ≤ C * (l : ℝ) ^ (-δ) * (boxSum ν l / (l : ℝ) ^ 3))
    (hl : 1 ≤ l) (hlR : l ≤ R) :
    prefixMaximum ν R ^ 3 * (R : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((R : ℝ) / l) *
      amplitude ν l ≤ prefixMaximum ν R ^ 4 * C * ((R : ℝ)^2 / (l : ℝ)^(2 + δ)) := by
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hl.trans hlR)
  have hp : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hH := zero_lt_one.trans_le (one_le_prefixMaximum hν (hl.trans hlR))
  have hx : boxSum ν l / (l : ℝ)^3 ≤ prefixMaximum ν R / (l : ℝ)^(3 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right (boxSum_le_prefixMaximum ν hl hlR) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hp, show (3/2 + 3/2 : ℝ) = ↑(3 : ℕ) by norm_num,
      Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hx (by positivity))) (by positivity)).trans_eq ?_
  rw [Real.sqrt_div hR.le, Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_two,
    ← three_halves_mul_sqrt hR, ← three_halves_mul_sqrt hp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Rounding the intermediate radius up keeps the full lower bound
on the denominator in the deeply stopped contribution. -/
private theorem choose_inner_radius (hδ : 0 < δ) (hd : δ ≤ 1) (hR : 1 ≤ R)
    (hlarge : 16 ≤ (R : ℝ) ^ (δ / 4)) :
    ∃ l : ℕ, 1 ≤ l ∧ 8*l ≤ R ∧
      Real.sqrt ((l : ℝ) / R) ≤ Real.sqrt 2 * (R : ℝ) ^ (-(δ / 8)) ∧
      (R : ℝ)^2 / (l : ℝ)^(2 + δ) ≤ (R : ℝ) ^ (-(δ / 8)) := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let u := (R : ℝ) ^ (1 - δ / 4)
  let l := ⌈u⌉₊
  have hu : 1 ≤ u := Real.one_le_rpow h1 (by linarith only [hd])
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hu' : u ≤ l := Nat.le_ceil u
  have hl : (l : ℝ) ≤ 2*u :=
    (Nat.ceil_lt_add_one hup.le).le.trans (by linarith only [hu])
  refine ⟨l, Nat.ceil_pos.mpr hup, ?_, ?_, ?_⟩
  · have hx : 16 * u ≤ (R : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hlarge hup.le).trans_eq ?_
      unfold u
      rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
    have h : 8 * (l : ℝ) ≤ R := by linarith only [hl, hx]
    exact_mod_cast h
  · refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hl hp.le)).trans_eq ?_
    rw [mul_div_assoc, Real.sqrt_mul zero_le_two]
    unfold u
    rw [← Real.rpow_sub_one hp.ne', Real.sqrt_eq_rpow ((R : ℝ) ^ _),
      ← Real.rpow_mul hp.le, show (1 - δ/4 - 1) * (1/2) = -(δ/8) by ring]
  · have hpow := Real.rpow_le_rpow hup.le hu' (by positivity : 0 ≤ 2 + δ)
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow).trans ?_
    unfold u
    rw [← Real.rpow_mul hp.le, ← Real.rpow_two (R : ℝ), ← Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by
      nlinarith only [hδ, mul_le_mul_of_nonneg_left hd hδ.le])

private theorem prefix_fourth (hν : IsFreeBoundaryState betaChi ν) (hfold : FoldBound ν)
    (hpower : PowerBound ν) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ᶠ R : ℕ in atTop,
      (R : ℝ) ^ η ≤ D * prefixMaximum ν R ^ 4 := by
  obtain ⟨B, hB, hstop⟩ := hfold
  obtain ⟨d, C, hd, hC, hbound⟩ := hpower
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd one_pos
  refine ⟨δ/8, B * (Real.sqrt 2 + C), by positivity, by positivity, ?_⟩
  have ht : Tendsto (fun R : ℕ => (R : ℝ) ^ (δ/4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, ht.eventually_ge_atTop 16] with R hR hlarge
  have h1 : 1 ≤ R := by omega
  have hH := zero_lt_one.trans_le (one_le_prefixMaximum hν h1)
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr h1
  obtain ⟨l, hl, hlR, hs, ht⟩ := choose_inner_radius hδ (min_le_right _ _) h1 hlarge
  have ha : amplitude ν l ≤ C * (l : ℝ) ^ (-δ) * (boxSum ν l / (l : ℝ)^3) := by
    have hx := Threshold.boxSum_pos hν l
    refine (hbound l hl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hC.le) (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl) (neg_le_neg (min_le_left _ _))
  have hfirst := mul_le_mul_of_nonneg_left hs (pow_nonneg hH.le 4)
  have hsecond := (charge_cost hν hC ha hl (by omega : l ≤ R)).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  have h := (hstop R hR l hl hlR).trans (mul_le_mul_of_nonneg_left
    (add_le_add hfirst hsecond) hB.le)
  rw [Real.rpow_neg hp.le] at h
  rw [← one_le_div (by positivity : 0 < (R : ℝ) ^ (δ / 8)), div_eq_mul_inv]
  exact h.trans_eq (by ring)

/-- An eventual fourth-power bound gives a single positive lower constant
also on the finitely many smaller cubes. -/
private theorem prefixGrowth_of_fourth (hν : IsFreeBoundaryState betaChi ν)
    {η D : ℝ} (hη : 0 < η) (hD : 0 < D)
    (h : ∀ᶠ R : ℕ in atTop, (R : ℝ)^η ≤ D * prefixMaximum ν R ^ 4) :
    PrefixGrowth ν := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let c := D⁻¹ ^ (↑(4:ℕ) : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc4 : c^4 = D⁻¹ := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine ⟨η/4, min c (((N:ℝ)+1)^(η/4))⁻¹, by positivity, by positivity, fun R hR => ?_⟩
  have hH := one_le_prefixMaximum hν (show 1 ≤ R by omega)
  rcases le_or_gt N R with hr|hr
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (zero_le_one.trans hH) ?_
    rw [mul_pow, hc4, ← Real.rpow_mul_natCast (Nat.cast_nonneg R),
      show η / 4 * ↑(4 : ℕ) = η by push_cast; ring]
    exact (inv_mul_le_iff₀ hD).mpr (hN R hr)
  · have hr' : (R : ℝ) ≤ (N : ℝ) + 1 :=
      (Nat.cast_le.mpr hr.le).trans (le_add_of_nonneg_right zero_le_one)
    have hu := Real.rpow_le_rpow (Nat.cast_nonneg _) hr' (by positivity : 0 ≤ η/4)
    refine (mul_le_mul (min_le_right _ _) hu (by positivity) (by positivity)).trans ?_
    rwa [inv_mul_cancel₀ (by positivity : ((N:ℝ)+1)^(η/4) ≠ 0)]

/-- Combine finite stopping with a power gain on the second harmonic.
The resulting exponent can be taken to be min(δ, 1) / 32. -/
theorem prefixGrowth_of_fold (hν : IsFreeBoundaryState betaChi ν)
    (hfold : FoldBound ν) (hpower : PowerBound ν) : PrefixGrowth ν := by
  obtain ⟨_, _, hη, hD, h⟩ := prefix_fourth hν hfold hpower
  exact prefixGrowth_of_fourth hν hη hD h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
