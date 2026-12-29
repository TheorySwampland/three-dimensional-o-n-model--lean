module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power margins for the logarithmic window and for the last step of the descent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

private theorem small_power {a K ε : ℝ} (ha : 0 < a) (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ → K * d ^ a ≤ ε := by
  let z := (ε / K) ^ a⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos (div_pos hε hK) _
  refine ⟨min 1 z, lt_min zero_lt_one hz, min_le_left _ _, fun d hd hδ => ?_⟩
  calc
    K * d ^ a ≤ K * z ^ a :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hd.le (hδ.trans (min_le_right _ _)) ha.le) hK.le
    _ = ε := by
      unfold z
      rw [← Real.rpow_mul (div_nonneg hε.le hK.le), inv_mul_cancel₀ ha.ne',
        Real.rpow_one, mul_div_cancel₀ ε hK.ne']

theorem power {σ B : ℝ} (hs : 0 < σ) (hs' : σ ≤ 3 / 4) (hB : 0 < B) :
    ∃ γ > (0 : ℝ), ∀ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x d r : ℝ,
      0 < d → d ≤ δ → x ≤ d → r ≤ B * (1 - Real.log d) →
      C * Real.exp (γ * r) * (x + (d ^ (3 * σ / 4 : ℝ)) ^ (3 / 2 : ℝ)) ≤ d ^ σ := by
  let t := σ / 16
  have ht : 0 < t := div_pos hs (by norm_num)
  let γ := t / B
  have hγ : 0 < γ := div_pos ht hB
  have hγB : γ * B = t := div_mul_cancel₀ _ hB.ne'
  refine ⟨γ, hγ, fun C hC => ?_⟩
  obtain ⟨δ, hδ, hδ₁, hsmall⟩ := small_power ht (by positivity : 0 < 2 * C * Real.exp t)
    (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨δ, hδ, fun x d r hd hdd hx hr => ?_⟩
  have hupper : d ≤ 1 := hdd.trans hδ₁
  have hd' : d ≤ d ^ (9 * σ / 8 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd hupper
      (show 9 * σ / 8 ≤ 1 by linarith only [hs'])
  have hsum : x + (d ^ (3 * σ / 4 : ℝ)) ^ (3 / 2 : ℝ) ≤ 2 * d ^ (9 * σ / 8 : ℝ) := by
    rw [← Real.rpow_mul hd.le, show (3 * σ / 4 * (3 / 2) : ℝ) = 9 * σ / 8 by ring, two_mul]
    exact add_le_add (hx.trans hd') le_rfl
  have hexp : Real.exp (γ * r) ≤ Real.exp t * d ^ (-t) := by
    rw [Real.rpow_def_of_pos hd, ← Real.exp_add, Real.exp_le_exp]
    calc
      γ * r ≤ γ * (B * (1 - Real.log d)) := mul_le_mul_of_nonneg_left hr hγ.le
      _ = t + Real.log d * (-t) := by rw [← mul_assoc, hγB]; ring
  have hpower : -t + 9 * σ / 8 = t + σ := by
    dsimp [t]
    ring
  calc
    _ ≤ C * Real.exp (γ * r) * (2 * d ^ (9 * σ / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le (Real.exp_nonneg _))
    _ ≤ C * (Real.exp t * d ^ (-t)) * (2 * d ^ (9 * σ / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity)
    _ = (2 * C * Real.exp t) * (d ^ (-t) * d ^ (9 * σ / 8 : ℝ)) := by ring
    _ = ((2 * C * Real.exp t) * d ^ t) * d ^ σ := by
      rw [← Real.rpow_add hd, hpower, Real.rpow_add hd]
      exact (mul_assoc _ _ _).symm
    _ ≤ 1 * d ^ σ := mul_le_mul_of_nonneg_right (hsmall d hd hdd) (Real.rpow_nonneg hd.le _)
    _ = d ^ σ := one_mul _

theorem last {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ δ > (0 : ℝ), ∀ d : ℝ, 0 < d → d ≤ δ →
      C * (d ^ (3 / 4 : ℝ)) ^ (3 / 2 : ℝ) ≤ ε * d := by
  obtain ⟨δ, hδ, _, hsmall⟩ := small_power (show (0 : ℝ) < 1 / 8 by norm_num) hC hε
  refine ⟨δ, hδ, fun d hd hdd => ?_⟩
  rw [← Real.rpow_mul hd.le, show (3 / 4 * (3 / 2) : ℝ) = 1 / 8 + 1 by norm_num,
    Real.rpow_add hd, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsmall d hd hdd) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
