module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Merge.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Basic

/-! The jump of the second charge from a wide record to a flat scale in the
logarithmic form used by the merging of scales, non-gaussianity/reconnect/product.md,
(3), for three and four components. The only input is the lower bound for the
averaged triple at wide records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.Critical (susceptibility slidingConstant slidingConstant_pos)
open QuantumFieldTheory.SpinField.NonGaussian.Budget (dyadicLog)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The deficit of the box sum in infrared units. -/
def deficit (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) : ℝ :=
  2 * n - dyadicLog (susceptibility ν) n

theorem susceptibility_pos (h : BoundaryState β ν) (R : ℕ) : 0 < susceptibility ν R :=
  QuantumFieldTheory.SpinField.Critical.susceptibility_pos (fun x => (h.point x).1) R

/-- The exponential of the deficit in terms of the box sums. -/
theorem deficit_power (h : BoundaryState β ν) (r s : ℕ) :
    (4 : ℝ) ^ (-((s : ℝ) - r + deficit ν s - deficit ν r)) =
      (susceptibility ν (2 ^ s) / susceptibility ν (2 ^ r)) ^ 2 *
        ((2 : ℝ) ^ r / 2 ^ s) ^ 6 := by
  have hs := susceptibility_pos h (2 ^ s)
  have hr := susceptibility_pos h (2 ^ r)
  have h2 : (0 : ℝ) < 2 := two_pos
  have e1 : susceptibility ν (2 ^ s) / susceptibility ν (2 ^ r) =
      (2 : ℝ) ^ (dyadicLog (susceptibility ν) s - dyadicLog (susceptibility ν) r) := by
    rw [Real.rpow_sub h2, dyadicLog, dyadicLog, Real.rpow_logb h2 (by norm_num) hs,
      Real.rpow_logb h2 (by norm_num) hr]
  have e2 : (2 : ℝ) ^ r / 2 ^ s = (2 : ℝ) ^ ((r : ℝ) - s) := by
    rw [Real.rpow_sub h2, Real.rpow_natCast, Real.rpow_natCast]
  rw [e1, e2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2.le,
    ← Real.rpow_mul h2.le, ← Real.rpow_add h2, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul h2.le]
  congr 1
  unfold deficit
  push_cast
  ring

/-- A small increment of the deficit means growth by a factor three. -/
theorem grow_of_deficit (h : BoundaryState β ν) {s : ℕ}
    (hd : deficit ν (s + 1) - deficit ν s < 2 - Real.logb 2 3) :
    3 * susceptibility ν (2 ^ s) ≤ susceptibility ν (2 * 2 ^ s) := by
  have hs := susceptibility_pos h (2 ^ s)
  have hs' := susceptibility_pos h (2 ^ (s + 1))
  have h1 : Real.logb 2 (3 * susceptibility ν (2 ^ s)) <
      Real.logb 2 (susceptibility ν (2 ^ (s + 1))) := by
    rw [Real.logb_mul (by norm_num) hs.ne']
    unfold deficit dyadicLog at hd
    push_cast at hd
    linarith only [hd]
  rw [← pow_succ']
  exact ((Real.logb_lt_logb_iff one_lt_two (by positivity) hs').mp h1).le

/-- The second charge does not collapse between a wide record and a later flat
scale, for at most four components. -/
theorem double_of_wide (h : BoundaryState β ν) (hN : N.val ≤ 4) (hij : i ≠ j)
    (hA : Tensor.Average i j ν (5 / 2) ((2 : ℝ) ^ (5 / 2 : ℝ))) :
    ∃ δ > 0, ∃ c > 0, ∃ j₀ : ℕ, ∀ r ≥ j₀, ∀ s ≥ r,
      Merge.Wide (fun n => double i j ν (2 ^ n)) r → deficit ν (s + 1) - deficit ν s < δ →
        c * (4 : ℝ) ^ (-((s : ℝ) - r + deficit ν s - deficit ν r)) * double i j ν (2 ^ r) ≤
          double i j ν (2 ^ s) := by
  obtain ⟨κ, Λ, R₁, hκ, hR₁, hfar⟩ := double_scale hij hN h (by norm_num) hA
  obtain ⟨M, hM⟩ := exists_nat_ge (max Λ 1)
  have hMΛ : Λ ≤ M := (le_max_left _ _).trans hM
  have hM1 : (1 : ℝ) ≤ M := (le_max_right _ _).trans hM
  obtain ⟨K, R₂, hK, hR₂, hnear⟩ := Growth.comparable (exchange hij h) (reflected hij h)
    (Growth.profile h hij) (show (0 : ℝ) ≤ 5 / 2 by norm_num) ((2 : ℝ) ^ (5 / 2 : ℝ)) M
  have hσ := slidingConstant_pos
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hδ : 0 < 2 - Real.logb 2 3 := by
    have : Real.logb 2 3 < Real.logb 2 4 := Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      at this
    norm_num at this ⊢
    exact this
  refine ⟨_, hδ, min κ (1 / (K * slidingConstant ^ 2)), lt_min hκ (by positivity),
    max 3 (max R₁ R₂), fun r hr s hs hw hd => ?_⟩
  have hr3 : 3 ≤ r := (le_max_left _ _).trans hr
  have hpow : r < 2 ^ r := Nat.lt_two_pow_self
  have hR1 : R₁ ≤ 2 ^ r := ((le_max_left _ _).trans ((le_max_right _ _).trans hr)).trans hpow.le
  have hR2 : R₂ ≤ 2 ^ r := ((le_max_right _ _).trans ((le_max_right _ _).trans hr)).trans hpow.le
  have hrec : IsRecord (double i j ν) (5 / 2) ((2 : ℝ) ^ (5 / 2 : ℝ)) (2 ^ r) := by
    refine Current.record_wide h hij (by norm_num) ?_
    rw [Current.record_log (two_le_card hij) h hij]
    exact fun l hl => hw l hl
  have hXs := susceptibility_pos h (2 ^ s)
  have hXr := susceptibility_pos h (2 ^ r)
  have hbr : 0 < double i j ν (2 ^ r) := (Growth.profile h hij).double_pos _
  have hRS : 2 ^ r ≤ 2 ^ s := Nat.pow_le_pow_right two_pos hs
  rw [deficit_power h]
  set E := (susceptibility ν (2 ^ s) / susceptibility ν (2 ^ r)) ^ 2 *
    ((2 : ℝ) ^ r / 2 ^ s) ^ 6 with hE
  have hE0 : 0 < E := by positivity
  have hr2 : (0 : ℝ) < 2 ^ r := by positivity
  have hs2 : (0 : ℝ) < 2 ^ s := by positivity
  have hNc : (0 : ℝ) < 2 / N := by positivity
  by_cases hc : Λ * (2 : ℝ) ^ r ≤ 2 ^ s
  · have he : 8 * 2 ^ (s - 3) = 2 ^ s := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      congr 1
      omega
    have hg := grow_of_deficit h hd
    have h1 := hfar (2 ^ r) (2 ^ (s - 3)) hR1 (by rw [he]; push_cast; exact hc) hrec (by
      rw [he, bulk_eq h, bulk_eq h]
      have := mul_le_mul_of_nonneg_left hg hNc.le
      linarith only [this])
    rw [he, bulk_eq h, bulk_eq h] at h1
    push_cast at h1
    have h2 : κ * E * double i j ν (2 ^ r) ≤ double i j ν (2 ^ s) := by
      have hP : 0 < (2 / (N : ℝ) * susceptibility ν (2 ^ r)) ^ 2 * ((2 : ℝ) ^ s) ^ 6 := by
        positivity
      refine le_of_mul_le_mul_left ?_ hP
      refine le_trans (le_of_eq ?_) h1
      rw [hE]
      field_simp
    refine le_trans ?_ h2
    gcongr
    exact min_le_left _ _
  · push Not at hc
    have hSM : 2 ^ s ≤ M * 2 ^ r := by
      have : (2 : ℝ) ^ s ≤ M * 2 ^ r := hc.le.trans (mul_le_mul_of_nonneg_right hMΛ hr2.le)
      exact_mod_cast this
    have hM0 : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le hM1)
    have h1 := (hnear (2 ^ r) hR2 hrec (2 ^ s)
      (hRS.trans (Nat.le_mul_of_pos_left _ hM0)) hSM).2.2.2
    have h2 := h.scale (2 ^ r) (2 ^ s) (by positivity) hRS
    push_cast at h2
    have h3 : susceptibility ν (2 ^ s) / susceptibility ν (2 ^ r) ≤
        slidingConstant * (2 ^ s / 2 ^ r) ^ 2 := by
      rw [div_le_iff₀ hXr]
      rw [div_le_iff₀ (by positivity)] at h2
      refine h2.trans_eq ?_
      field_simp
    have h4 : (2 : ℝ) ^ r / 2 ^ s ≤ 1 := by
      rw [div_le_one hs2]
      exact_mod_cast hRS
    have h5 : E ≤ slidingConstant ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2)
        (show (0 : ℝ) ≤ (2 ^ r / 2 ^ s) ^ 6 by positivity)
      refine h6.trans ?_
      have h7 : (slidingConstant * ((2 : ℝ) ^ s / 2 ^ r) ^ 2) ^ 2 * (2 ^ r / 2 ^ s) ^ 6 =
          slidingConstant ^ 2 * (2 ^ r / 2 ^ s) ^ 2 := by
        field_simp
      rw [h7]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) h4)
    have h8 : min κ (1 / (K * slidingConstant ^ 2)) * E ≤ 1 / K := by
      refine (mul_le_mul (min_le_right _ _) h5 hE0.le (by positivity)).trans_eq ?_
      field_simp
    refine (mul_le_mul_of_nonneg_right h8 hbr.le).trans ?_
    rw [one_div, inv_mul_le_iff₀ hK0]
    exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
