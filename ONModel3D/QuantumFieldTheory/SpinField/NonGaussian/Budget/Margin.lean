module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Short cost (5) and the two cases of the margin calculation in
growth/budget.md. A fixed relaxation from 5/3 to 7/4 suffices at the
outermost exponent. All finite errors are displayed before taking limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

/-- The coefficient μ for a short interval with net charge c. -/
def shortRate (c C : ℝ) (k₀ : ℕ) : ℝ := c / ((2 + C) * k₀)

/-- Loss for the initial value, final remainder and one gap. -/
def endError (x₀ C : ℝ) (k₀ k J : ℕ) : ℝ := |x₀| + (2 + C) * ((k : ℝ) + k₀ + J)

/-- Additional gap and sliding losses for each long interval. -/
def longError (C : ℝ) (k₀ J : ℕ) : ℝ := C / 2 + (2 + C) * ((k₀ : ℝ) + J)

variable {x : ℕ → ℝ} {C η μ c : ℝ} {k₀ k J N : ℕ} {L : List Segment}

theorem shortRate_pos (hc : 0 < c) (hC : 0 ≤ C) (hk₀ : 0 < k₀) :
    0 < shortRate c C k₀ := by
  unfold shortRate
  positivity

theorem shortRate_le_one (hc : c ≤ 1) (hC : 0 ≤ C) (hk₀ : 0 < k₀) :
    shortRate c C k₀ ≤ 1 := by
  have h₀ : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  apply (div_le_iff₀ (by positivity : 0 < (2 + C) * k₀)).mpr
  linarith only [h₀, hc, mul_nonneg hC (Nat.cast_nonneg (α := ℝ) k₀)]

theorem shortRate_mul (c : ℝ) (hC : 0 ≤ C) (hk₀ : 0 < k₀) :
    shortRate c C k₀ * ((2 + C) * k₀) = c :=
  div_mul_cancel₀ _ (by positivity)

/-- The positive part in (5) and the exact number of possible gaps. -/
theorem Selection.short_cost (h : Selection x C η k₀ k J N L) (hC : 0 ≤ C)
    (hμ : 0 ≤ μ) (hc : μ * ((2 + C) * k₀) = c) :
    μ * max (gapGain x N L - 5/6 * gapLength k N L) 0 ≤
      c * shortCount L +
      μ * ((2 + C) * ((k₀ : ℝ) + J) * ((longCount L : ℝ) + 1) + (2 + C) * k) := by
  have hu : max (gapGain x N L - 5/6 * gapLength k N L) 0 ≤
      (2 + C) * (k₀ * (shortCount L : ℝ) + ((k₀ : ℝ) + J) * ((longCount L : ℝ) + 1) + k) :=
    max_le (by linarith only [h.short]) (by positivity)
  refine (mul_le_mul_of_nonneg_left hu hμ).trans_eq ?_
  rw [← hc]
  ring

/-- For a small gap fraction, the outer bound alone leaves a margin. -/
private theorem small_gap {n X X₀ B Z U : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hμ : μ ≤ 1) (hη : η ≤ μ/48)
    (hX : X ≤ 7/4 * n) (hs : Z ≤ (1 + η) * B + U) (hb : B ≤ n/8) :
    X - n + μ/64 * n ≤ (X - X₀ - Z) / 2 + |X₀| + U := by
  have hp := mul_le_mul_of_nonneg_right (show 1 + η ≤ 9/8 by linarith only [hη, hμ]) hB
  have hm := mul_le_mul_of_nonneg_right hμ hn
  linarith only [hn, hp, hm, hX, hs, hb, hU, le_abs_self X₀, abs_nonneg X₀]

/-- For a large gap fraction, the short charges compensate the excess
over slope one. U pays for the terminal remainder, E for the clearances. -/
private theorem large_gap {n B Z T U E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hη : 0 ≤ η) (hη₁ : η ≤ μ/48)
    (hs : Z ≤ (1 + η) * B + U)
    (ht : μ * max (Z - 5/6 * B) 0 ≤ T + μ * (E + U)) (hb : n/8 ≤ B) :
    μ/64 * n ≤ B - Z + T + U + E := by
  have hs' := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hμ₁)
  have ht' := (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ).trans ht
  have hd := mul_le_mul_of_nonneg_right hη₁ hB
  have he := mul_nonneg (sub_nonneg.mpr hμ₁) hE
  have hi := mul_nonneg (mul_nonneg hμ hη) hB
  have hm := mul_le_mul_of_nonneg_left hb hμ
  linarith only [hs', ht', hd, he, hi, hm, mul_nonneg hμ hB]

/-- Gross margin for the *same* selection, before the long-interval
loss τ and fixed endpoint errors are absorbed. -/
theorem Selection.margin (h : Selection x C η k₀ k J N L) (hg : Growth x C)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hc : μ * ((2 + C) * k₀) = c)
    (hη : 0 ≤ η) (hη₁ : η ≤ μ/48) (hN : x N ≤ 7/4 * N) :
    x N - N + μ/64 * N ≤ longGain x L / 2 + c * shortCount L +
      endError (x 0) C k₀ k J + longError C k₀ J * longCount L := by
  have hC := hg.nonneg
  have hB := h.toAdmissible.gap_nonneg
  have hE : 0 ≤ (2 + C) * ((k₀ : ℝ) + J) := by positivity
  unfold endError longError
  rcases le_total (gapLength k N L) ((N : ℝ)/8) with hb | hb
  · have hsmall := small_gap (X₀ := x 0) (Nat.cast_nonneg N) hB (by positivity) hμ₁
      hη₁ hN h.slow hb
    have hshort : 0 ≤ c * shortCount L := by rw [← hc]; positivity
    have hlong : 0 ≤ (C / 2 + (2 + C) * ((k₀ : ℝ) + J)) * longCount L := by positivity
    unfold gapGain at hsmall
    linarith only [hsmall, hshort, hlong, hE]
  · have hlarge := large_gap hB (by positivity) hμ hμ₁ hη hη₁ h.slow
      (h.short_cost hC hμ hc) hb
    unfold gapGain at hlarge
    linarith only [hlarge, h.toAdmissible.longGain_le hg, le_abs_self (x 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
