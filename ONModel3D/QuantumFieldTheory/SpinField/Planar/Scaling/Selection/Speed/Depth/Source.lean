module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Width
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A point attaining half the weighted supremum remains late and
detects the full envelope at its own time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Source

open Filter Real
open scoped Topology

private theorem twice_error {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) :
    ∀ᶠ u : ℝ in atTop, 2 * error γ u ≤ error β u := by
  filter_upwards [error_rpow_le hγ (half_pos one_pos),
    (tendsto_rpow_atTop (hβ.trans hγ)).eventually_ge_atTop (2 * log 2)] with u hu hp
  have hh : error γ u ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ exp (-log 2) := by
        rw [error, ← exp_mul, exp_le_exp]
        linarith only [hp]
      _ = _ := by rw [exp_neg, exp_log two_pos, one_div]
  have hprod := mul_le_mul_of_nonneg_left hh (rpow_nonneg (error_pos γ u).le (1 / 2 : ℝ))
  rw [← rpow_add (error_pos γ u), show (1/2 : ℝ) + 1/2 = 1 by norm_num, rpow_one] at hprod
  linarith only [hprod, hu]

theorem choose {b : ℝ → ℝ} {B t₀ η β γ : ℝ} {t : ℕ → ℝ}
    (hη : 0 < η) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hβ : 0 < β) (hβ' : β < 1) (hγ : β < γ) (ht : Tendsto t atTop atTop)
    (ha : ∀ i, error β (t i) ≤ exponential b t₀ η (t i)) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ (∀ i, t₀ ≤ s i) ∧
      (∀ i, exponential b t₀ η (t i) ≤ 2 * exp (-η * |s i - t i|) * b (s i)) ∧
      (∀ i, exponential b t₀ η (s i) ≤ 2 * b (s i)) ∧
      ∀ᶠ i in atTop, error γ (s i) ≤ b (s i) := by
  have hpos (i : ℕ) : 0 < exponential b t₀ η (t i) := (error_pos β _).trans_le (ha i)
  have hBp := (hpos 0).trans_le (exponential_le hη.le hb hB _)
  have hex (i : ℕ) : ∃ s ≥ t₀, exponential b t₀ η (t i) ≤ 2 * exp (-η * |s - t i|) * b s := by
    obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (half_lt_self (hpos i))
    refine ⟨s, s.property, ((div_lt_iff₀' two_pos).mp hs).le.trans_eq ?_⟩
    ring
  choose s hs hm using hex
  have hdiff (i : ℕ) : η * |s i - t i| ≤ t i ^ β + log (2 * B) := by
    have h := (ha i).trans ((hm i).trans
      (mul_le_mul_of_nonneg_left (hB (s i) (hs i)) (mul_nonneg two_pos.le (exp_pos _).le)))
    rw [mul_assoc, mul_left_comm (2 : ℝ)] at h
    have hlog := log_le_log (error_pos β (t i)) h
    rw [error, log_exp, log_mul (exp_pos _).ne' (mul_pos two_pos hBp).ne', log_exp] at hlog
    linarith only [hlog]
  have hpow : Tendsto (fun u : ℝ => u ^ (β - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hβ')
  have hst : Tendsto s atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      ht.eventually (hpow.eventually (ge_mem_nhds (half_pos hη))),
      ht.eventually_ge_atTop (2 * (η * a + log (2 * B)) / η)] with i hi hp hl
    change t i ^ (β - 1) ≤ η / 2 at hp
    rw [rpow_sub_one hi.ne', div_le_iff₀ hi] at hp
    have hleft := mul_le_mul_of_nonneg_left (neg_le_abs (s i - t i)) hη.le
    apply le_of_mul_le_mul_left _ hη
    linarith only [hleft, hdiff i, hp, (div_le_iff₀ hη).mp hl]
  refine ⟨s, hst, hs, hm, ?_, ?_⟩
  · intro i
    apply le_of_mul_le_mul_left _ (Equator.Peak.weight_pos η (s i) (t i))
    refine ((Equator.Peak.weight_exponential hη.le hb hB (s i) (t i)).trans (hm i)).trans_eq ?_
    rw [Equator.Peak.weight]
    ring
  · obtain ⟨L, hL⟩ := (Equator.Peak.eventually_slow hβ hβ' hη).exists
    filter_upwards [hst.eventually_ge_atTop L, ht.eventually_ge_atTop L,
      hst.eventually (twice_error hβ hγ)] with i hi hj he
    have hl : error β (s i) ≤ 2 * b (s i) := by
      apply le_of_mul_le_mul_left _ (Equator.Peak.weight_pos η (s i) (t i))
      refine ((hL (s i) hi (t i) hj).trans ((ha i).trans (hm i))).trans_eq ?_
      rw [Equator.Peak.weight]
      ring
    linarith only [hl, he]

theorem error_window {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (R : ℝ) (hR : 0 < R) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s - t| ≤ R → error β t ≤ 2 * error β s := by
  let ρ := log 2 / R
  have hρ : 0 < ρ := div_pos (log_pos one_lt_two) hR
  obtain ⟨L, hL⟩ := (Equator.Peak.eventually_slow hβ hβ' hρ).exists
  filter_upwards [eventually_ge_atTop (L + R)] with t ht
  intro s hs
  have ht' : L ≤ t := by linarith only [ht, hR]
  have hs' : L ≤ s := by linarith only [ht, (abs_le.mp hs).1]
  have he := hL t ht' s hs'
  rw [Equator.Peak.weight, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), abs_sub_comm t s] at he
  have hbound := mul_le_mul_of_nonneg_left hs hρ.le
  rw [show ρ * R = log 2 from div_mul_cancel₀ _ hR.ne'] at hbound
  have he' := exp_le_exp.mpr hbound
  rw [exp_log two_pos] at he'
  exact he.trans (mul_le_mul_of_nonneg_right he' (error_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Source
end
