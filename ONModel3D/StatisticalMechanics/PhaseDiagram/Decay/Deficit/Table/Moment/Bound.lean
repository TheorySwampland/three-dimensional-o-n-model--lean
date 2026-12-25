module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Integrate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Factorial
public import Mathlib.Algebra.Order.Field.GeomSum

/-! The conditional mixed tensor from the scalar moments of a corrected overlap,
non-gaussianity/positive/polynomial.md (2). It holds from `j = 4` on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory ProbabilityTheory

/-- The truncated tail of the exponential series beyond a large multiple of `J`. -/
theorem tail_le {A J : ℝ} (hA : 1 ≤ A) (hJ : 4 ≤ J) {M : ℕ} (hM : 2000 * (A + 1) * J ≤ M) :
    ∑ b ∈ Ico (M + 1) (4 * M + 1), (22 * J ^ (0.97:ℝ)) ^ b / (b.factorial : ℝ) ≤
      1 / 29 * J ^ (-(2 * A * J)) := by
  have J0 : 0 < J := by linarith
  have term (b) (hb : b ∈ Ico (M + 1) (4 * M + 1)) :
      (22 * J ^ (0.97:ℝ)) ^ b / (b.factorial : ℝ) ≤ (1 / 30) ^ b * J ^ (-(2 * A * J)) := by
    have hb1 : (M:ℝ) ≤ b := by exact_mod_cast (Nat.le_succ M).trans (mem_Ico.1 hb).1
    have hb2 : 2000 * (A + 1) * J ≤ b := hM.trans hb1
    have b0 : (0:ℝ) < b := lt_of_lt_of_le (by positivity) hb2
    have f0 : (0:ℝ) < b.factorial := by exact_mod_cast b.factorial_pos
    have s1 : (22 * J ^ (0.97:ℝ)) ^ b / (b.factorial : ℝ) ≤ (66 * J ^ (0.97:ℝ) / b) ^ b := by
      rw [div_pow, div_le_div_iff₀ f0 (by positivity)]
      calc (22 * J ^ (0.97:ℝ)) ^ b * (b:ℝ) ^ b ≤
            (22 * J ^ (0.97:ℝ)) ^ b * (3 ^ b * b.factorial) := by gcongr; exact pow_le_factorial b
        _ = (66 * J ^ (0.97:ℝ)) ^ b * b.factorial := by
            rw [show 66 * J ^ (0.97:ℝ) = 22 * J ^ (0.97:ℝ) * 3 by ring, mul_pow _ (3:ℝ)]; ring
    have s2 : 66 * J ^ (0.97:ℝ) / b ≤ 1 / 30 * J ^ (-0.03:ℝ) := by
      have e : J ^ (0.97:ℝ) = J * J ^ (-0.03:ℝ) := by
        nth_rw 2 [← Real.rpow_one J]; rw [← Real.rpow_add J0]; norm_num
      rw [e, div_le_iff₀ b0]
      have : 66 * J ≤ 1 / 30 * b := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (Real.rpow_nonneg J0.le (-0.03:ℝ))]
    have s3 : (J ^ (-0.03:ℝ)) ^ b ≤ J ^ (-(2 * A * J)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul J0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    refine s1.trans ((pow_le_pow_left₀ (by positivity) s2 b).trans ?_)
    rw [mul_pow]
    gcongr
  refine (sum_le_sum term).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
  have : ((1:ℝ) / 30) ^ (M + 1) ≤ 1 / 30 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The size of the mixed moments and of the truncation error. -/
theorem mixed_le {A J B x t : ℝ} (hA : 1 ≤ A) (hJ : 4 ≤ J) (hB : 1 ≤ B) (hx : 0 ≤ x) {M : ℕ}
    (hM : 2000 * (A + 1) * J ≤ M) (ht : 0 ≤ t) (ht2 : t ≤ 2 * J ^ (0.44:ℝ)) :
    B ^ 2 * J ^ x * partialExp M (t * J ^ (0.53:ℝ)) + 3 / 2 * (B * J ^ (A * J)) ^ 2 *
        ∑ b ∈ Ico (M + 1) (4 * M + 1), (11 * (t * J ^ (0.53:ℝ))) ^ b / (b.factorial : ℝ) ≤
      2 * B ^ 2 * J ^ x * Real.exp (2 * J) := by
  have J0 : 0 < J := by linarith
  have J1 : 1 ≤ J := by linarith
  have e97 : J ^ (0.44:ℝ) * J ^ (0.53:ℝ) = J ^ (0.97:ℝ) := by rw [← Real.rpow_add J0]; norm_num
  have h97 : t * J ^ (0.53:ℝ) ≤ 2 * J ^ (0.97:ℝ) := by
    rw [← e97, ← mul_assoc]; gcongr
  have le1 : J ^ (0.97:ℝ) ≤ J := by
    nth_rw 2 [← Real.rpow_one J]; exact Real.rpow_le_rpow_of_exponent_le J1 (by norm_num)
  have p1 : partialExp M (t * J ^ (0.53:ℝ)) ≤ Real.exp (2 * J) :=
    (partialExp_le_exp (by positivity)).trans (Real.exp_le_exp.2 (by linarith))
  have p2 : ∑ b ∈ Ico (M + 1) (4 * M + 1), (11 * (t * J ^ (0.53:ℝ))) ^ b / (b.factorial : ℝ) ≤
      1 / 29 * J ^ (-(2 * A * J)) := by
    refine (sum_le_sum fun b _ => ?_).trans (tail_le hA hJ hM)
    have : 11 * (t * J ^ (0.53:ℝ)) ≤ 22 * J ^ (0.97:ℝ) := by linarith
    gcongr
  have p3 : (J ^ (A * J)) ^ 2 * J ^ (-(2 * A * J)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul J0.le, ← Real.rpow_add J0]
    norm_num
    ring_nf
    simp
  have x1 : 1 ≤ J ^ x := Real.one_le_rpow J1 hx
  have e1 : 1 ≤ Real.exp (2 * J) := Real.one_le_exp (by positivity)
  have p4 : 3 / 2 * (B * J ^ (A * J)) ^ 2 * ∑ b ∈ Ico (M + 1) (4 * M + 1),
      (11 * (t * J ^ (0.53:ℝ))) ^ b / (b.factorial : ℝ) ≤ B ^ 2 * J ^ x * Real.exp (2 * J) := by
    calc _ ≤ 3 / 2 * (B * J ^ (A * J)) ^ 2 * (1 / 29 * J ^ (-(2 * A * J))) := by gcongr
      _ = 3 / 58 * B ^ 2 * ((J ^ (A * J)) ^ 2 * J ^ (-(2 * A * J))) := by ring
      _ = 3 / 58 * B ^ 2 := by rw [p3, mul_one]
      _ ≤ B ^ 2 * 1 * 1 := by nlinarith [sq_nonneg B]
      _ ≤ _ := by gcongr
  have p5 : B ^ 2 * J ^ x * partialExp M (t * J ^ (0.53:ℝ)) ≤ B ^ 2 * J ^ x * Real.exp (2 * J) := by
    gcongr
  linarith

/-- The crude bound on the wild event in numbers. -/
theorem wild_le {A J B : ℝ} (hA : 1 ≤ A) (hJ : 4 ≤ J) (hB : 1 ≤ B) {M c : ℕ}
    (hM : 2000 * (A + 1) * J ≤ M) (hc : (c:ℝ) ≤ J) :
    (J ^ (-(4 * A * J)) / B ^ 2 * (B * J ^ (A * J)) ^ 4 + (J ^ (-(4 * A * J)) / B ^ 2)⁻¹ *
      ((J ^ (-((12 * A + 4) * J)) * (4 ^ (4 * c) * (4 * (J ^ (2 * A)) ^ (4 * c))) +
        (J ^ (-((12 * A + 4) * J)))⁻¹ * (J ^ (0.53:ℝ) / J ^ (0.55:ℝ)) ^ (8 * M)) / 2)) / 2 ≤
      2 * B ^ 2 := by
  have J0 : 0 < J := by linarith
  have J1 : 1 ≤ J := by linarith
  have B0 : 0 < B := by linarith
  have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  set y := J ^ (-(4 * A * J)) with hy
  have y0 : 0 < y := by positivity
  have p1 : y * (J ^ (A * J)) ^ 4 = 1 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul J0.le, ← Real.rpow_add J0,
      show -(4 * A * J) + A * J * ((4:ℕ):ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have p2 : J ^ (-((12 * A + 4) * J)) * (4 ^ (4 * c) * (4 * (J ^ (2 * A)) ^ (4 * c))) ≤ 4 * y := by
    have h4 : (4:ℝ) ^ (4 * c) ≤ J ^ (4 * J) := by
      calc (4:ℝ) ^ (4 * c) ≤ J ^ (4 * c) := by gcongr
        _ = J ^ ((4 * c : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ J ^ (4 * J) := Real.rpow_le_rpow_of_exponent_le J1 (by push_cast; linarith)
    have h5 : (J ^ (2 * A)) ^ (4 * c) ≤ J ^ (8 * A * J) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul J0.le]
      refine Real.rpow_le_rpow_of_exponent_le J1 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0:ℝ) ≤ 8 * A)]
    calc _ ≤ J ^ (-((12 * A + 4) * J)) * (J ^ (4 * J) * (4 * J ^ (8 * A * J))) := by gcongr
      _ = 4 * (J ^ (-((12 * A + 4) * J)) * J ^ (4 * J) * J ^ (8 * A * J)) := by ring
      _ = 4 * y := by
        rw [← Real.rpow_add J0, ← Real.rpow_add J0, hy]; congr 2; ring
  have p3 : (J ^ (-((12 * A + 4) * J)))⁻¹ * (J ^ (0.53:ℝ) / J ^ (0.55:ℝ)) ^ (8 * M) ≤ y := by
    rw [← Real.rpow_sub J0, ← Real.rpow_neg J0.le, ← Real.rpow_natCast, ← Real.rpow_mul J0.le,
      ← Real.rpow_add J0, hy]
    refine Real.rpow_le_rpow_of_exponent_le J1 ?_
    push_cast
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A) J0.le]
  have p4 : (y / B ^ 2)⁻¹ * ((4 * y + y) / 2) = 5 / 2 * B ^ 2 := by field_simp; norm_num
  have p5 : y / B ^ 2 * (B * J ^ (A * J)) ^ 4 = B ^ 2 := by
    rw [mul_pow, show y / B ^ 2 * (B ^ 4 * (J ^ (A * J)) ^ 4) =
      B ^ 4 / B ^ 2 * (y * (J ^ (A * J)) ^ 4) by ring, p1]
    field_simp
  have p6 : (y / B ^ 2)⁻¹ * ((J ^ (-((12 * A + 4) * J)) * (4 ^ (4 * c) *
      (4 * (J ^ (2 * A)) ^ (4 * c))) + (J ^ (-((12 * A + 4) * J)))⁻¹ *
        (J ^ (0.53:ℝ) / J ^ (0.55:ℝ)) ^ (8 * M)) / 2) ≤ (y / B ^ 2)⁻¹ * ((4 * y + y) / 2) := by
    gcongr
  rw [p5]
  rw [p4] at p6
  nlinarith [sq_nonneg B]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
