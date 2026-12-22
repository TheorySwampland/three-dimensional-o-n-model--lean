module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Moment

/-! Apply the short-step estimate after projecting the bridge and its
first two time moments onto the lattice words. A success probability at a
fixed word can be obtained by integration over an independent wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial

open MeasureTheory
open scoped ENNReal

variable {W : Type*} {P T S σ : W → ℝ≥0∞} {c C l : ℝ}

/-- Sum an unnormalized function of the bridge word with a given weight. -/
def weighted (σ P : W → ℝ≥0∞) : ℝ≥0∞ := ∑' w, σ w * P w

theorem weighted_le (hσ : σ ≤ 1) (P : W → ℝ≥0∞) :
    weighted σ P ≤ ∑' w, P w :=
  tsum_le_tsum fun w => mul_le_of_le_one_left zero_le (hσ w)

theorem weighted_split (hσ : σ ≤ 1) (P : W → ℝ≥0∞) :
    weighted σ P + weighted (1 - σ) P = ∑' w, P w := by
  unfold weighted
  rw [← tsum_add]
  exact tsum_congr fun w => by
    rw [← add_mul, Pi.sub_apply, add_tsub_cancel_of_le (hσ w), Pi.one_apply, one_mul]

/-- The probability of keeping a word, including the reserve on failure. -/
def keepChance (l : ℝ) (σ : W → ℝ≥0∞) (w : W) : ℝ≥0∞ :=
  ENNReal.ofReal l + ENNReal.ofReal (1 - l) * σ w

theorem weighted_keepChance (l : ℝ) (σ P : W → ℝ≥0∞) :
    weighted (keepChance l σ) P =
      ENNReal.ofReal l * (∑' w, P w) + ENNReal.ofReal (1 - l) * weighted σ P := by
  simp only [weighted, keepChance, add_mul, mul_assoc, tsum_add, ENNReal.tsum_mul_left]

/-- A collection of word masses `P`, time integrals `T`, and squared-time
integrals `S`. The time variable is already in units of `m(s)`. -/
structure WordEstimate (P T S σ : W → ℝ≥0∞) (c C : ℝ) : Prop where
  finite : ∑' w, P w ≠ ∞
  chance : σ ≤ 1
  square : ∀ w, SquareBound c C (P w) (T w) (S w)
  first : ENNReal.ofReal c * (∑' w, P w) ≤ ∑' w, T w
  second : (∑' w, S w) ≤ ENNReal.ofReal C * ∑' w, P w
  screened : weighted σ T ≤ ENNReal.ofReal (c / 2) * ∑' w, P w

namespace WordEstimate

theorem rejected (h : WordEstimate P T S σ c C) (hc : 0 < c) (hC : 0 < C) :
    c ^ 2 / (4 * C) * (∑' w, P w).toReal ≤ (weighted (1 - σ) P).toReal := by
  have hnot : (1 - σ) ≤ 1 := fun _ => tsub_le_self
  have hs : SquareBound c C (weighted (1 - σ) P) (weighted (1 - σ) T)
      (weighted (1 - σ) S) := SquareBound.series fun w => (h.square w).mul ((1 - σ) w)
  exact rejected_mass hc hC h.finite (weighted_le hnot P)
    (h.first.trans_eq (weighted_split h.chance T).symm)
    ((weighted_le hnot S).trans h.second) h.screened hs

theorem success (h : WordEstimate P T S σ c C) (hc : 0 < c) (hC : 0 < C) :
    (weighted σ P).toReal ≤ (1 - c ^ 2 / (4 * C)) * (∑' w, P w).toReal := by
  have hp := ne_top_of_le_ne_top h.finite (weighted_le h.chance P)
  have hq := ne_top_of_le_ne_top h.finite (weighted_le (show 1 - σ ≤ 1 from fun _ => tsub_le_self) P)
  have he := congrArg ENNReal.toReal (weighted_split h.chance P)
  rw [ENNReal.toReal_add hp hq] at he
  linarith only [he, h.rejected hc hC]

theorem loss_le_one (h : WordEstimate P T S σ c C) (hc : 0 < c) (hC : 0 < C)
    (hm : (∑' w, P w) ≠ 0) : c ^ 2 / (4 * C) ≤ 1 := by
  apply le_of_mul_le_mul_right _ (ENNReal.toReal_pos hm h.finite)
  rw [one_mul]
  exact (h.rejected hc hC).trans (ENNReal.toReal_mono h.finite
    (weighted_le (show 1 - σ ≤ 1 from fun _ => tsub_le_self) P))

/-- The mass comparison, including a vanishing incoming response. -/
theorem retained (h : WordEstimate P T S σ c C) (hc : 0 < c) (hC : 0 < C)
    (hl : 0 ≤ l) (hl' : l ≤ 1 / 2) :
    weighted (keepChance l σ) P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-cost c C)) * ∑' w, P w := by
  rw [weighted_keepChance]
  by_cases hm : (∑' w, P w) = 0
  · have hz := nonpos_iff_eq_zero.mp ((weighted_le h.chance P).trans_eq hm)
    simp [hm, hz]
  have hp := ne_top_of_le_ne_top h.finite (weighted_le h.chance P)
  have hf := h.finite
  have hη := h.loss_le_one hc hC hm
  rw [(cost_spec hc hC hη).2, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl,
    ENNReal.toReal_ofReal (show 0 ≤ 1 - l by linarith only [hl']),
    ENNReal.toReal_ofReal (show 0 ≤ 1 - c ^ 2 / (4 * C) / 2 by linarith only [hη])]
  have h₁ := mul_le_mul_of_nonneg_left (h.success hc hC) (show 0 ≤ 1 - l by linarith only [hl'])
  have h₂ := mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ c ^ 2 / (4 * C) * (∑' w, P w).toReal by positivity)
  linarith only [h₁, h₂]

end WordEstimate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial
end
