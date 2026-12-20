module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Star
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Definition
import Mathlib.Tactic.Linarith

/-! Sum the one-site inequality over the torus, keeping the diagonal
term of the full susceptibility. See continuity/star.md, lines 30–42. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {L : Side} {β c : ℝ}

theorem pair_nonneg_all (N : ℕ+) (hb : 0 ≤ β) (L : Side) (x y : Cube L) :
    0 ≤ pair N β (project L) x y := by
  rw [← pair_shift N β (project L) x y (-x), neg_add_cancel]
  exact pair_nonneg N hb L _

theorem star_sum (N : ℕ+) (L : Side) (β : ℝ) (y : Cube L) :
    (∑ a : Ray, β * pair N β (project L) (endpoint L a) y) =
      ∫ η, ⟪field L β η, (η y).val⟫_ℝ ∂(torusLaw N β (project L)).toMeasure := by
  have hi (a : Ray) : Integrable (fun η : PeriodicConfig N (Cube L) =>
      β * ⟪(η (endpoint L a)).val, (η y).val⟫_ℝ) (torusLaw N β (project L)).toMeasure := by
    have hc : Continuous (fun η : PeriodicConfig N (Cube L) =>
        ⟪(η (endpoint L a)).val, (η y).val⟫_ℝ) :=
      (continuous_subtypeVal.comp (continuous_apply _)).inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp (continuous_apply _))
    exact (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul β
  simp only [field, sum_inner, real_inner_smul_left, pair]
  rw [integral_finsetSum _ (fun a _ => hi a)]
  simp only [integral_const_mul]

theorem chi_le (hb : 0 ≤ β) (hc : 0 ≤ c) (hs : 6 * β * c < 1)
    (h : ∀ y : Cube L, y ≠ 0 → pair N β (project L) 0 y ≤
      c * ∑ a : Ray, β * pair N β (project L) (endpoint L a) y) :
    chi N β L ≤ 1 / (1 - 6 * β * c) := by
  have hr (y : Cube L) : pair N β (project L) 0 y ≤ (if y = 0 then 1 else 0) +
      c * ∑ a : Ray, β * pair N β (project L) (endpoint L a) y := by
    by_cases hy : y = 0
    · subst y
      rw [pair_self, ite_eq_left rfl]
      exact le_add_of_nonneg_right (mul_nonneg hc (Finset.sum_nonneg fun a _ =>
        mul_nonneg hb (pair_nonneg_all N hb L _ _)))
    · rw [ite_eq_right hy, zero_add]
      exact h y hy
  have ht := Finset.sum_le_sum (s := Finset.univ) fun y _ => hr y
  rw [pair_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ← Finset.mul_sum, Finset.sum_comm] at ht
  simp only [← Finset.mul_sum, pair_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have hray : (Fintype.card Ray : ℝ) = 6 := by norm_num [Ray]
  rw [hray] at ht
  rw [chi, le_div_iff₀ (sub_pos.mpr hs)]
  linarith only [ht]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
