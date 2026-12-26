module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.High
import Mathlib.Tactic

/-! Apply the annulus estimate to a pair of terminal tails. Its relaxed
threshold pays for the original tail weighted by the inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream
open Leaf (Side)

private theorem comparison_cost {A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) :
    2 + 4 * ((1 + 32*A)/Spot.size C) ≤ (2:ℝ)^18 * A * C := by
  have h₁ : 1 ≤ A*C := one_le_mul_of_one_le_of_one_le hA hC
  have h₂ : C ≤ A*C := le_mul_of_one_le_left (zero_le_one.trans hC) hA
  rw [Spot.size,div_div_eq_mul_div,div_one]
  linarith only [h₁,h₂]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (u : E → ℝ) {ν : Measure (Snapshot N V E)}
    {C A B s a b : ℝ}

theorem integral_high (h : Spot.Compares G u s B C A ν) (hA : 1 ≤ A)
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hs : 0 < s)
    (j : Spot.Site V E) (hi : Integrable (Spot.tail G u s (B/4) j) ν) :
    Integrable (high G u s B C j) ν ∧
    (∫ x, high G u s B C j x ∂ν) ≤
      (2:ℝ)^18 * A * C * ∫ x, Spot.tail G u s (B/4) j x ∂ν := by
  have hf := integrable_tail G u hs hB hi
  have hp : Annulus.Input ν (radius G C j) (Spot.tail G u s B j)
      (Spot.tail G u s (B/4) j) (Spot.size C) A :=
    ⟨size_pos hC, zero_le_one.trans hA, (continuous_radius G C j).measurable,
      ae_of_all _ (radius_nonneg G hC j), hf, hi, ae_of_all _ (tail_nonneg G u hs _ j),
      ae_of_all _ (tail_nonneg G u hs _ j), (h j).2⟩
  have hm := ae_of_all ν (tail_mono G u hs (show B/4 ≤ B by linarith only [hB]) j)
  obtain ⟨hi',h'⟩ := hp.total hm
  refine ⟨(hf.const_mul 2).fun_add (hi'.const_mul 4),?_⟩
  unfold high
  rw [integral_add (hf.const_mul 2) (hi'.const_mul 4),integral_const_mul,integral_const_mul]
  have hg : 0 ≤ ∫ x, Spot.tail G u s (B/4) j x ∂ν := integral_nonneg (tail_nonneg G u hs _ j)
  refine (add_le_add (mul_le_mul_of_nonneg_left (integral_mono_ae hf hi hm) two_pos.le)
    (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (comparison_cost hA hC) hg

variable [IsProbabilityMeasure ν]

theorem integral_payment (h : Spot.Compares G u s (1/(2*b)) C A ν) (hA : 1 ≤ A)
    (ha : 0 < a) (hah : a ≤ Spot.size C) (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s)
    (j : Spot.Site V E) (hi : Integrable (Spot.tail G u s (1/(2*b)/4) j) ν) :
    Integrable (payment G u s b C a j) ν ∧
    (∫ x, payment G u s b C a j x ∂ν) ≤
      (2:ℝ)^18 * A * C * (∫ x, Spot.tail G u s (1/(2*b)/4) j x ∂ν) +
        b⁻¹ * ((2:ℝ)^26 * A * C^2 * a) := by
  obtain ⟨hi',hu⟩ := integral_high G u h hA hC (by positivity) hs j hi
  obtain ⟨hl,hv⟩ := integral_low G h hA hC ha hah j
  refine ⟨hi'.fun_add (hl.const_mul _),?_⟩
  unfold payment
  rw [integral_add hi' (hl.const_mul _),integral_const_mul]
  exact add_le_add hu (mul_le_mul_of_nonneg_left hv (inv_pos.mpr hb).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end
