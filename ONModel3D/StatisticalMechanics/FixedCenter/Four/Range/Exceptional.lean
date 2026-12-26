module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Rate

/-! Bounds after averaging. The rare-site and spectral estimates
enter only through upper bounds on their first moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Upper

variable {n u α M h : ℝ} (c : Numeric u α M h) (hn : 0 ≤ n)
include c hn

theorem Numeric.enlarge : n ≤ slack u ^ 30 * n :=
  le_mul_of_one_le_left hn (one_le_pow₀ c.Lone)

theorem Numeric.tail_cost {X : ℝ}
    (hx : X ≤ slack u ^ 30 * probability u α / M ^ 2 * n) :
    (cutoff u α / M + M) * X ≤ 2 * rate u * (slack u ^ 30 * n) := by
  have hm := c.Mpos
  have hz := c.zpos
  have hl := c.Lone
  calc
    _ ≤ (cutoff u α / M + M) * (slack u ^ 30 * probability u α / M ^ 2 * n) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (cutoff u α * probability u α / M ^ 3 + probability u α / M) *
        (slack u ^ 30 * n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [c.tiny_rare, c.rare])
      (by positivity)

theorem Numeric.width_cost {E : ℝ}
    (he : E ≤ slack u ^ 30 * probability u α * n) :
    E / M ≤ rate u * (slack u ^ 30 * n) := by
  have hl := c.Lone
  refine (div_le_div_of_nonneg_right he c.Mpos.le).trans ?_
  calc
    _ = probability u α / M * (slack u ^ 30 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c.rare (by positivity)

theorem Numeric.exceptional_cost {E F : ℝ}
    (he : E ≤ slack u ^ 30 * probability u α * n)
    (hf : F ≤ slack u ^ 30 / M ^ 2 * n) :
    h / (cutoff u α ^ 2 * M ^ 3) * (n + E / M ^ 4 + M ^ 2 * F) ≤
      6 * rate u * (slack u ^ 30 * n) := by
  have hl := c.Lone
  have hm := c.Mpos
  have hh := c.hpos
  have h₁ : E / M ^ 4 ≤ slack u ^ 30 * n := by
    rw [div_le_iff₀ (by positivity)]
    exact he.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c.ple (by positivity)) hn).trans_eq (by ring))
  have h₂ : M ^ 2 * F ≤ slack u ^ 30 * n :=
    (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans_eq (by field_simp)
  calc
    _ ≤ h / (cutoff u α ^ 2 * M ^ 3) * (3 * (slack u ^ 30 * n)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, c.enlarge hn]) (by positivity)
    _ ≤ 2 * rate u * (3 * (slack u ^ 30 * n)) :=
      mul_le_mul_of_nonneg_right c.column (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
