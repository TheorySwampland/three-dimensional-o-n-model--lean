module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Trial

/-!
# The iteration of the fixed-template subtraction

The contraction is strictly smaller than the guaranteed fraction retained by
the reference. The resulting drift estimate is uniform in the upper endpoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ : ℝ} {c : Part}
    {ε C H θ e M L : ℝ} {V X : Observable} {r t n k : ℕ}

namespace Trial

local notation "w" => antipodal ν Δ c V
local notation "l" => antipodal ν Δ c X
local notation "b" => trialRatio ν Δ c V X
local notation "D" => residual ν Δ c V X

/-- Telescoping to any upper endpoint, including points between two doublings. -/
theorem drift (h : Trial ν Δ c ε C H θ e V X r t) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) (m : ℕ) (hnm : n ≤ m) :
    |b m - b n| * w n ≤ e / θ * M := by
  let q := (1 / 2 : ℝ) ^ (ε / 2)
  have hp : 0 < 1 - θ := by linarith [h.tol.quarter]
  have hq : q + θ ≤ 1 - θ := by unfold q; linarith [h.tol.margin]
  have hcost : 0 < e / θ := div_pos h.tol.error h.tol.pos
  generalize hgap : m - n = d
  induction d using Nat.strong_induction_on generalizing n M with
  | ind d ih =>
    let j := min m (2 * n)
    have hn' : 0 < n := h.first_pos.trans_le hn
    have hnj : n ≤ j := le_min hnm (by omega)
    have hj : j ≤ 2 * n := min_le_right _ _
    have hdiff : |b m - b j| * w j ≤ e / θ * (q * M) := by
      by_cases hm : m ≤ 2 * n
      · rw [show j = m from min_eq_left hm, sub_self, abs_zero, zero_mul]
        exact mul_nonneg hcost.le (mul_nonneg (by unfold q; positivity) hM.nonneg)
      · rw [show j = 2 * n from min_eq_right (le_of_not_ge hm)]
        exact ih (m - 2 * n) (by omega) (by omega) (h.contract hn hM) (by omega) rfl
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = |b m - b n| * ((1 - θ) * w n) := by ring
      _ ≤ |b m - b n| * w j :=
        mul_le_mul_of_nonneg_left (h.lower hn hnj hj) (abs_nonneg _)
      _ ≤ (|b m - b j| + |b j - b n|) * w j :=
        mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (h.ref.positive j (hn.trans hnj)).le
      _ ≤ e / θ * (q * M) + e * M := by
        rw [add_mul]
        exact add_le_add hdiff (h.change hn hM hnj hj).1
      _ = (q + θ) * (e / θ * M) := by
        have := h.tol.pos
        field_simp
      _ ≤ (1 - θ) * (e / θ * M) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg hcost.le hM.nonneg)

/-- A uniform power law for the trial residual from its starting radius. -/
theorem decay (h : Trial ν Δ c ε C H θ e V X r t)
    (hM : PredictionBound ε r t (D t) M) (hn : t ≤ n) :
    PredictionBound ε r n (D n) (2 * 2 ^ (ε / 2) * ((t : ℝ) / n) ^ (ε / 2) * M) := by
  let η := ε / 2
  have hη : 0 < η := half_pos h.tol.exponent
  have ht := h.first_pos
  let P := fun k => PredictionBound ε r k (D k) (((t : ℝ) / k) ^ η * M)
  have h₀ : P t := by
    simpa only [P, div_self (show (t : ℝ) ≠ 0 by positivity), Real.one_rpow, one_mul]
      using hM
  have step (k : ℕ) (hk : t ≤ k) (hP : P k) : P (2 * k) := by
    have hc := h.contract hk hP
    change PredictionBound _ _ _ _ ((1 / 2 : ℝ) ^ η * (((t : ℝ) / k) ^ η * M)) at hc
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity),
      div_mul_div_comm, one_mul] at hc
    simpa only [P, Nat.cast_mul, Nat.cast_ofNat] using hc
  obtain ⟨k, hk, hkn, hn', hP⟩ := cover_doubling ht h₀ step n hn
  refine (h.between hk hP hkn hn').mono ?_
  have hk' : 0 < (k : ℝ) := by exact_mod_cast ht.trans_le hk
  have hn'' : 0 < (n : ℝ) := by exact_mod_cast ht.trans_le hn
  have hd : (t : ℝ) / k ≤ 2 * ((t : ℝ) / n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hk' hn'', mul_assoc]
    have hle : (n : ℝ) ≤ 2 * k := by exact_mod_cast hn'
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hv := Real.rpow_le_rpow (by positivity) hd hη.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hv
  rw [← mul_assoc, mul_assoc (2 : ℝ) (2 ^ (ε / 2))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hM.nonneg

end Trial
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
