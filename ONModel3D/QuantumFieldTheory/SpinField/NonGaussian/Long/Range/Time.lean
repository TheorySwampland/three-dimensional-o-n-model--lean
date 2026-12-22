module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Time-unit comparison of `returnmark/transfer.md` (4).
The exponent used for smoothing is chosen only after ε. The final
constant is chosen before the block length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range

open Budget Filter

variable {b g X : ℕ → ℝ} {ρ p ε C₀ K T U A : ℝ} {i j v : ℕ}

theorem log_time_unit (hb : ∀ n, 0 < b n) (hX : ∀ n, 0 < X n) (j v : ℕ) :
    Real.logb 2 (((2 : ℝ)^v)^3 * b (2^v) * X (2^j) / X (2^v)) =
      3 * (v : ℝ) + dyadicLog b v + dyadicLog X j - dyadicLog X v := by
  have hv := hb (2^v)
  rw [Real.logb_div (mul_pos (by positivity) (hX _)).ne' (hX _).ne',
    Real.logb_mul (by positivity) (hX _).ne', Real.logb_mul (by positivity) hv.ne',
    log_volume]
  rfl

/-- Convert the estimate at an actual maximizing radius back to the
integer-radius envelope. Only the dyadic rounding factor 2^p is paid. -/
theorem time_of_log (hb : ∀ n, 0 < b n) (hm : Antitone b) (hX : ∀ n, 0 < X n)
    (hp : 0 ≤ p) (hw : dyadicWeight b p j = ((2 : ℝ)^i / 2^j)^p * b (2^i))
    (hl : 3 * (j : ℝ) + p + p * ((i : ℝ) - j) + dyadicLog b i ≤
      A + ε * ((v : ℝ) - j) + (3 * (v : ℝ) + dyadicLog b v + dyadicLog X j - dyadicLog X v)) :
    time b p (2^j) ≤ (2 : ℝ)^A * (2 : ℝ)^(ε * ((v : ℝ) - j)) *
      (((2 : ℝ)^v)^3 * b (2^v) * X (2^j) / X (2^v)) := by
  have h₁ := weight_le_dyadicWeight hb hm hp j
  rw [hw] at h₁
  rw [time, Nat.cast_pow, Nat.cast_two]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((2 : ℝ)^j)^3)).trans ?_
  have hbi := hb (2^i)
  have hbv := hb (2^v)
  have hxj := hX (2^j)
  have hxv := hX (2^v)
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity), log_volume,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
    log_dyadic_term hb, Real.logb_mul (by positivity) (by positivity),
    log_time_unit hb hX, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
  linarith only [hl]

/-- Long-segment time comparison for a chosen smoothing exponent. The
starting radius s = 2^v alone is required to be qualified. Neither the
inner radius d nor all intermediate pairs enter that requirement. -/
theorem time_comparison (hb : ∀ n, 0 < b n) (hm : Antitone b)
    (hg : ∀ n, 0 < g n) (hX : ∀ n, 0 < X n) (hx : Monotone X) (hU : 0 < U)
    (hu : ∀ i : ℕ, g (2^i) * ((2 : ℝ)^i)^3 ≤ U * X (2^i))
    (hρ : 0 ≤ ρ) (hp : ρ < p) (hp' : p < 3) (he : (3 - p) * ρ ≤ ε * (p - ρ))
    (hC₀ : 0 < C₀) (hs : Shell b g X ρ C₀)
    (hT : 0 < T) (ht : RecordTransfer b g p T) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ v : ℕ in atTop,
      Charge.Regular b (-ρ) C₀ (2^v) → ∀ j ≤ v, v ≤ j + k →
        time b p (2^j) ≤ C * (2 : ℝ)^(ε * ((v : ℝ) - j)) *
          (((2 : ℝ)^v)^3 * b (2^v) * X (2^j) / X (2^v)) := by
  obtain ⟨K, hK, hl⟩ := hs
  let A := p + Real.logb 2 T + Real.logb 2 U + Real.logb 2 K +
    (3 - p) * Real.logb 2 C₀ / (p - ρ)
  refine ⟨(2 : ℝ)^A, by positivity, fun k => ?_⟩
  obtain ⟨L, hw⟩ := bounded_witness hb hm hC₀ hρ hp k
  filter_upwards [hl, ht.bounded L] with v hv hv' hs j hj hk
  obtain ⟨i, hi, hL, hr, hmax, hgap⟩ := hw v hs j hj hk
  have hg' := log_axial hg hX hK hU (hv hs) (hu i)
  have ht' := log_transfer hb hg hT (hv' i (hi.trans hj) hL hr)
  have hm' := gap_loss hp hp' he hj hgap
  have hx' := dyadicLog_mono hX hx hi
  refine time_of_log hb hm hX (hρ.trans hp.le) hmax ?_
  unfold A
  linarith only [hg', ht', hm', hx']

/-- Equation (4) with the offset j of `growth/long.md`, so that
the actual radius d is 2^(v-j). The parameter C is independent of k. -/
theorem smoothed_time (hb : ∀ n, 0 < b n) (hm : Antitone b)
    (hg : ∀ n, 0 < g n) (hX : ∀ n, 0 < X n) (hx : Monotone X) (hU : 0 < U)
    (hu : ∀ i : ℕ, g (2^i) * ((2 : ℝ)^i)^3 ≤ U * X (2^i))
    (hρ : 3/2 < ρ) (hρ' : ρ < 3) (hC₀ : 0 < C₀) (he : 0 < ε)
    (hs : Shell b g X ρ C₀)
    (hs' : ∀ p : ℝ, ρ < p → p < 3 → Shell b g X p ((2 : ℝ)^p))
    (ho : ∀ p : ℝ, ρ < p → p < 3 → Outward b g X p ((2 : ℝ)^p)) :
    ∃ p : ℝ, ρ < p ∧ p < 3 ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ v : ℕ in atTop,
      Charge.Regular b (-ρ) C₀ (2^v) → ∀ j ≤ k, j ≤ v →
        time b p (2^(v-j)) ≤ C * (2 : ℝ)^(ε * j) *
          (((2 : ℝ)^v)^3 * b (2^v) * X (2^(v-j)) / X (2^v)) := by
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  obtain ⟨p, hp, hp', hpe⟩ := smoothing_exponent hρ₀ hρ' he
  obtain ⟨T, hT, ht⟩ := recordTransfer hb hm (hρ₀.trans hp).le
    (hs' p hp hp') (ho p hp hp')
  obtain ⟨C, hC, h⟩ := time_comparison hb hm hg hX hx hU hu hρ₀.le hp hp' hpe hC₀ hs hT ht
  refine ⟨p, hp, hp', C, hC, fun k => ?_⟩
  filter_upwards [h k] with v hv hs j hj hjv
  have hh := hv hs (v-j) (Nat.sub_le _ _) (by omega)
  rwa [Nat.cast_sub hjv, sub_sub_cancel] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range
end
