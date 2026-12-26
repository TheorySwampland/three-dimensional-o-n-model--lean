module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Deficit
import Mathlib.Tactic

/-! Transfer a deficit at a long aspect ratio to a shorter one, using a
finite family of observed coordinates. Unobserved mixed mass and clipped
likelihood ratios are paid separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

theorem transfer (h : Density ν a b K) (h' : Density ν a' b' K)
    (r : Read μ X u v ν a b q) (r' : Read μ X u' v' ν a' b' q)
    (hX : ∀ᶠ n in atTop, Measurable (X n)) (hq : q ≤ 1) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hd : ∀ᶠ n in atTop,
      (∫ y, b y * b' y ∂ν) - (∫ x, v n x * v' n x ∂μ n) ≤ δ) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      |(∫ x, u n x * u' n x ∂μ n) - (∫ y, a y * a' y ∂ν)| ≤
        ε + 8 * (√(1-q) + √K / M + M^2 * δ) := by
  have hm : 0 < M := one_pos.trans_le hM
  let f := h.cut hM * h'.cut hM
  have hf (y) : 0 ≤ f y := mul_nonneg (h.cut_nonneg hM y) (h'.cut_nonneg hM y)
  have hf' (y) : f y ≤ M^2 :=
    (mul_le_mul (h.cut_le hM y) (h'.cut_le hM y) (h'.cut_nonneg hM y) hm.le).trans_eq (sq M).symm
  have h₀ := h.model_error h' hM
  filter_upwards [r.physical_error r' h h' hX hq hM (half_pos he),
    r.deficit r' h h' hX hf (sq_pos_of_pos hm) hf' hδ hd (half_pos he)] with n h₁ h₂
  refine (abs_sub_le _ (weight (μ n) (X n) (v n) (v' n) f) _).trans ?_
  refine (add_le_add h₁ ((abs_sub_le _ (weight ν id b b' f) _).trans
    (add_le_add h₂ ((abs_sub_comm _ _).le.trans h₀)))).trans ?_
  linarith only [sqrt_nonneg (1-q), div_nonneg (sqrt_nonneg K) hm.le,
    mul_nonneg (sq_nonneg M) hδ]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
