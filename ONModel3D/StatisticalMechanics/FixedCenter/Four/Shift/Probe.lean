module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Measure
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Borel

/-! Normalization of the joint entropy test. The unnormalized integral
is taken first over angles and then over the positive orthant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram Leaf MeasureTheory
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] {α T : Side E → ℝ} {s y : ℝ}

theorem lintegral_base (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    ∫⁻ x, ENNReal.ofReal (base u v α s T x) ∂XY.product (Vertex V E) =
      ENNReal.ofReal (density u v α 0 s T) := by
  rw [← integral_base, ofReal_integral_eq_lintegral_ofReal
    ((continuous_base _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun x => (base_pos _ _ _ _ _ x).le)]

variable [DecidableEq V] [DecidableEq E]

theorem lintegral_angle (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hT : Pos T)
    (hy : 0 < y) (hy' : y < 1/4) (b : Bool) {l : Side E → ℝ} (hl : ∀ i, |l i| ≤ 1) :
    3 * (∫⁻ x, ENNReal.ofReal (base u v α s T x * Real.exp (probe u v α s y b l T x))
      ∂XY.product (Vertex V E)) ≤ ENNReal.ofReal (density u v α 0 s T) +
        ENNReal.ofReal (moved u v α s (2*y) T) + ENNReal.ofReal (moved u v α s (-2*y) T) := by
  have hi : Integrable (fun x => base u v α s T x * Real.exp (probe u v α s y b l T x))
      (XY.product (Vertex V E)) :=
    ((continuous_base u v α s T).mul (continuous_probe u v α s y b l T).rexp) |>.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he := ENNReal.ofReal_le_ofReal (angle_probe u v ha hs hT hy hy' b hl)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
      mul_nonneg (base_pos _ _ _ _ _ x).le (Real.exp_pos _).le),
    ENNReal.ofReal_add (add_nonneg (density_pos _ _ _ _ _ _).le (moved_pos _ _ _ _ _ _).le)
      (moved_pos _ _ _ _ _ _).le,
    ENNReal.ofReal_add (density_pos _ _ _ _ _ _).le (moved_pos _ _ _ _ _ _).le] at he
  exact he

theorem integral_probe (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4)
    (b : Bool) {l : (Side E → ℝ) → Side E → ℝ} (hl : ∀ T, Pos T → ∀ i, |l T i| ≤ 1) :
    (∫⁻ T in {T : Side E → ℝ | Pos T}, ∫⁻ x, ENNReal.ofReal
      (base u v α s T x * Real.exp (probe u v α s y b (l T) T x)) ∂XY.product (Vertex V E)) ≤
    ∫⁻ T in {T : Side E → ℝ | Pos T}, ENNReal.ofReal (Leaf.density u v α 0 s T) := by
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by simp)).mp
  rw [← lintegral_const_mul' _ _ (by simp : (3 : ℝ≥0∞) ≠ ∞)]
  refine (setLIntegral_mono' (measurable_pos E) fun T hT =>
    lintegral_angle u v ha hs hT hy hy' b (hl T hT)).trans_eq ?_
  rw [lintegral_add_right _ (measurable_moved u v α s (-2*y)).ennreal_ofReal,
    lintegral_add_right _ (measurable_moved u v α s (2*y)).ennreal_ofReal,
    moved_integral, moved_integral]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
