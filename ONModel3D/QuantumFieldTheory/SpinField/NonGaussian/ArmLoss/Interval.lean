module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Optimization of the single-arm loss. Use J ≤ n-i directly in the
term δJ. This avoids dividing by 2-δ and needs only the upper half of
the sliding estimate on x. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget

variable {x b t : ℕ → ℝ} {δ C C₀ ε p : ℝ} {B M i n : ℕ}

/-- Once δ ≤ ε and M is large, the total loss per block and the cost
δJ of the gaps together consume at most ε(n-i) plus a fixed remainder. -/
theorem interval_of_span (hg : Growth x C₀) (hs : Step x b t δ C) (hc : 0 ≤ C)
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hM : 4 * C + 1 + C₀ ≤ ε/2 * M)
    (hm : Near x b t δ C B M) (hin : i < n) (hn : Good x δ n) :
    b i - t n ≤ (1 + ε) * ((n : ℝ) - i) - (x n - x i) / 2 +
      ((B : ℝ) + M + ε/2 * M) := by
  obtain ⟨J, q, hJ, hq, hb, hx⟩ := telescope hg hs hδ.le hc hm hin hn
  have he := hδ.trans_le hδε
  have hJ' : (J : ℝ) ≤ (n : ℝ) - i := by
    rw [← Nat.cast_sub hin.le]
    exact Nat.cast_le.mpr hJ
  have hq' : (q : ℝ) * M ≤ (n : ℝ) - i + M := by
    rw [← Nat.cast_sub hin.le]
    exact_mod_cast hq
  have hcap : ((min n (B + M) : ℕ) : ℝ) ≤ (B : ℝ) + M := by
    exact_mod_cast min_le_right n (B + M)
  have hgap := mul_le_mul hδε hJ' (Nat.cast_nonneg _) he.le
  have hstep := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) q)
  have hcount := mul_le_mul_of_nonneg_left hq' (show 0 ≤ ε/2 by positivity)
  linarith only [hb, hx, hgap, hstep, hcount, hcap, Nat.cast_nonneg (α := ℝ) (min i (B + M))]

/-- A fixed slope and step constant suffice for any larger error.
The near threshold is selected only after the span. -/
theorem Step.interval (hs : Step x b t δ C) (hg : Growth x C₀) (hc : 0 ≤ C)
    (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i n : ℕ, i < n → Good x δ n →
      b i - t n ≤ (1 + ε) * ((n : ℝ) - i) - (x n - x i) / 2 + K := by
  have he := hδ.trans_le hδε
  have h₀ := hg.nonneg
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 * C + 1 + C₀) / (ε / 2))
  have hm : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
  obtain ⟨B, hB⟩ := hs.near M hm
  have hspan := ((div_lt_iff₀' hp).mp hM).le
  exact ⟨(B : ℝ) + M + ε / 2 * M, by positivity,
    fun _ _ hin hn => interval_of_span hg hs hc hδ hδε hspan hB hin hn⟩

/-- Logarithmic form of (1) of `ratio/arm.md`, uniform over all inner
endpoints, with a single positive shell increment required at the outer one. -/
theorem Steps.interval (hs : Steps x b t) (hg : Growth x C₀) (hp : 0 < p) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i n : ℕ, i < n → Good x p n →
      b i - t n ≤ (1 + ε) * ((n : ℝ) - i) - (x n - x i) / 2 + K := by
  let δ := min ε (min p (5/6))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδp : δ ≤ p := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀ : δ ≤ 5/6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hc, h⟩ := hs δ hδ hδ₀
  obtain ⟨K, hk, hi⟩ := h.interval hg hc hδ (show δ ≤ ε from min_le_left _ _)
  exact ⟨K, hk, fun i n hin hn => hi i n hin (hn.mono hδp)⟩

/-- At inner radius one the initial value of x is a fixed additive cost.
Only a five-sixths record is needed, including in the presence of a long
initial gap. -/
theorem Steps.outer (hs : Steps x b t) (hg : Growth x C₀) (he : 0 < ε) :
    ∃ K : ℝ, ∀ n, IsRecord x (5/6) n →
      b 0 - t n ≤ (1 + ε) * n - x n / 2 + K := by
  obtain ⟨K, _, h⟩ := hs.interval hg (by norm_num : (0 : ℝ) < 5/6) he
  refine ⟨max (b 0 - t 0 + x 0 / 2) (K + x 0 / 2), fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · rw [Nat.cast_zero, mul_zero]
    linarith only [le_max_left (b 0 - t 0 + x 0 / 2) (K + x 0 / 2)]
  have hb := h 0 n hp (good_of_record hn hp le_rfl)
  rw [Nat.cast_zero] at hb
  linarith only [hb, le_max_right (b 0 - t 0 + x 0 / 2) (K + x 0 / 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
