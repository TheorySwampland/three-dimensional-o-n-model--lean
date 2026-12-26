module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Net
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Margin

/-! The gross margin scales linearly with the deficit from slope two.
All parameters of the long intervals are chosen after this margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length

open Filter NonGaussian NonGaussian.Budget
open scoped Topology

variable {x : ℕ → ℝ} {C c θ : ℝ} {k₀ : ℕ}

/-- In the small-gap estimate replace the real length by `4 * θ * N`
and preserve `2 * N - x N`. The large-gap estimate needs just the
same threshold on the gap length. The selected intervals stay fixed. -/
private theorem margin {η μ : ℝ} {k J N : ℕ} {L : List Segment}
    (h : Selection x C η k₀ k J N L) (hg : Budget.Growth x C)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hc : μ * ((2 + C) * k₀) = c)
    (hη : 0 ≤ η) (hη₁ : η ≤ μ/48) (hθ : 0 < θ) (hN : x N ≤ (2-θ) * N) :
    x N - N + μ * θ / 16 * N ≤ longGain x L / 2 + c * shortCount L +
      endError (x 0) C k₀ k J + longError C k₀ J * longCount L := by
  have hC := hg.nonneg
  have hB := h.toAdmissible.gap_nonneg
  let n : ℝ := 4 * θ * N
  have hn : 0 ≤ n := by unfold n; positivity
  unfold endError longError
  rcases le_total (gapLength k N L) (n / 8) with hb | hb
  · have hx : x N - 2 * (N - n) ≤ 7/4 * n := by
      unfold n
      linarith only [hN]
    have hs := Budget.small_gap (X₀ := x 0) hn hB (by positivity) hμ₁ hη₁ hx h.slow hb
    have hshort : 0 ≤ c * shortCount L := by rw [← hc]; positivity
    have hlong : 0 ≤ (C / 2 + (2 + C) * ((k₀ : ℝ) + J)) * longCount L := by positivity
    have hE : 0 ≤ (2 + C) * ((k₀ : ℝ) + J) := by positivity
    unfold gapGain n at hs
    linarith only [hs,hshort,hlong,hE]
  · have hl := Budget.large_gap hB (by positivity) hμ hμ₁ hη hη₁ h.slow
      (h.short_cost hC hμ hc) hb
    unfold gapGain n at hl
    linarith only [hl,h.toAdmissible.longGain_le hg,le_abs_self (x 0)]

theorem net (hg : Budget.Growth x C) (hc : 0 < c) (hc' : c ≤ 1) (hθ : 0 < θ)
    (h₀ : 0 < k₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (J : ℕ) (d : ℝ), ∀ᶠ k : ℕ in atTop, 0 < k ∧
        ∀ E : ℝ, ∀ᶠ N : ℕ in atTop, x N ≤ (2-θ)*N →
          ∃ L, Admissible x η k₀ k J N L ∧
            x N - N + ε*N + d * longCount L + E < totalCost x c τ L := by
  let μ := shortRate c C k₀
  have hμ : 0 < μ := shortRate_pos hc hg.nonneg h₀
  have hμ₁ : μ ≤ 1 := shortRate_le_one hc' hg.nonneg h₀
  have hε : 0 < μ * θ / 64 := by positivity
  refine ⟨_, hε, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < μ/48 by positivity)] with η hη
  filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ
  intro J d
  filter_upwards [eventually_gt_atTop 0, eventually_linear_gt hε (longError C k₀ J + d)]
    with k hk hcost
  refine ⟨hk, fun E => ?_⟩
  filter_upwards [eventually_linear_gt hε (endError (x 0) C k₀ k J + E)] with N he
  intro hN
  obtain ⟨L,hL⟩ := Budget.select hg hη.1.le h₀ hk J N
  refine ⟨L,hL.toAdmissible,?_⟩
  have hm := margin hL hg hμ.le hμ₁ (shortRate_mul c hg.nonneg h₀) hη.1.le hη.2.le hθ hN
  have hlen := mul_le_mul_of_nonneg_left hL.toAdmissible.long_length_le hε.le
  have hper := mul_le_mul_of_nonneg_right hcost.le (Nat.cast_nonneg (α := ℝ) (longCount L))
  have ht := mul_le_mul_of_nonneg_right hτ.2.le
    (show 0 ≤ (k : ℝ) * longCount L by positivity)
  rw [hL.toAdmissible.totalCost_eq]
  linarith only [hm,he,hlen,hper,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length
