module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Shell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the relative restoration estimate with its small additive
remainder. This uses the same threshold as the absolute estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale

variable {ν : State} {R : ℕ} {N B K J κ : ℝ} (t : Grid ν R N)
    {U : Finset Site} {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

private theorem normalize_ratio (hj : 1/N^4 ≤ J) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) *
        (N^(tolerance t.α/4) * J + 1/N^6)) (i : ℕ) (hi : i < t.f) :
    e i / (N^(tolerance t.α/4) * J) ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+1) := by
  have hn := t.size.base
  have hj₀ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have ht := hj.trans (le_mul_of_one_le_left hj₀.le t.shell_unit)
  rw [div_le_iff₀ (by positivity),add_mul]
  refine (he i hi).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [show B / N^4 * (1 / N^4) = B/N^8 by field_simp]
    exact div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_right₀ t.size.one (by norm_num))
  · rw [mul_assoc _ (1+1),add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ t.size.one (by norm_num : 4 ≤ 6))).trans ht))
      (mul_nonneg hB (t.whiteCost_nonneg K i))

theorem spend_ratio (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 1/N^4 ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) *
        (N^(tolerance t.α/4) * J + 1/N^6))
    (hfail : t.failure U G ≤ N^(-tolerance t.α))
    (hκ : 4 * κ ≤ tolerance t.α)
    (hroom : 4 * spendConstant t.C K B t.J ≤ N^(tolerance t.α/2)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤ N^(-κ) * J / 2 := by
  have hN := t.size.base
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  let D := N^(tolerance t.α/4) * J
  have hD : 0 < D := by unfold D; positivity
  have h₀ : 0 ≤ t.failure U G := integral_nonneg fun _ =>
    sum_nonneg fun _ _ => measureReal_nonneg
  have hs := t.spend_paid (e := fun i => e i / D) hu hn zero_le_one hk hr hB
    (t.normalize_ratio hj hB he) hfail le_rfl
    (by linarith : 4 * (tolerance t.α/4) ≤ tolerance t.α) hroom
  have hd := mul_le_mul_of_nonneg_right hs hD.le
  rw [add_mul,mul_one,show t.spend U (fun i => e i / D) * D = t.spend U e by
    unfold spend
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by dsimp only; rw [mul_assoc,div_mul_cancel₀ _ hD.ne']] at hd
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hJ.le t.shell_unit) (by positivity)) le_rfl).trans (hd.trans ?_)
  rw [show 1 / (N^(tolerance t.α/4))^2 * (1+1) / 4 * D =
    N^(-(tolerance t.α/4)) * J / 2 by
      unfold D
      rw [Real.rpow_neg hN.le]
      field_simp
      ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hκ])) hJ.le) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
