module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Extension
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Clipping the two readings gives a uniform profile-wide bound.
On the actual support the clipped values agree with the unmodified
small-count coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E) {s b K : ℝ} {ω : Snapshot N V E}

def coefficient (a : E → ℝ) (b s : ℝ) (k : Bool) (p : Profile N V E) (i : Side E) :=
  if terminal G a s p i ≤ b⁻¹ then
    max (-(4/b)) (min (4/b)
      ((if k then terminal G a s p i else -central G a s p i) / (size p i)^2))
  else 0

theorem measurable_coefficient (a : E → ℝ) (b : ℝ) (hs : 0 < s) (k : Bool) :
    Measurable (coefficient G a b s k) := by
  refine Measurable.of_eval fun i => ?_
  have hu := (continuous_terminal G a hs i).measurable
  have hv := (continuous_central G a hs i).measurable
  have hr : Measurable (fun p : Profile N V E => size p i) :=
    ((continuous_apply i).comp continuous_size).measurable
  unfold coefficient
  refine Measurable.ite (measurableSet_le hu measurable_const) ?_ measurable_const
  cases k
  · exact measurable_const.max (measurable_const.min (hv.neg.div (hr.pow_const 2)))
  · exact measurable_const.max (measurable_const.min (hu.div (hr.pow_const 2)))

theorem coefficient_bound (a : E → ℝ) (hb : 0 < b) (s : ℝ) (k : Bool)
    (p : Profile N V E) (i : Side E) : |coefficient G a b s k p i| ≤ 4/b := by
  unfold coefficient
  split
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [show 0 < 4/b by positivity])
      (min_le_left _ _)⟩
  rw [abs_zero]
  positivity

theorem slope_order (a : E → ℝ) (hs : 0 < s) (hK : s*K ≤ 1)
    (hq : Flow.Bounded K ω.1) (hT : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (i : Side E) : 0 ≤ W G a s ω i ∧ W G a s ω i ≤ U G a s ω i := by
  have ht := pos_of_box G hT
  refine ⟨Leaf.central_nonneg _ _ (amp_nonneg G _) a hs ht.nonneg i,
    Leaf.central_le _ _ (amp_nonneg G _) a hs ht.nonneg ?_⟩
  rw [div_eq_inv_mul]
  have hk : K ≤ s⁻¹ := by rwa [← one_div, le_div_iff₀ hs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hq.amp G true i).trans hk) (ht i).le

private theorem clamp {z r : ℝ} (hb : 0 < b) (hr : 1/2 ≤ r) (hz : |z| ≤ b⁻¹) :
    max (-(4/b)) (min (4/b) (z / r^2)) = z / r^2 := by
  have hr' : 0 < r := by linarith
  have h : |z/r^2| ≤ 4/b := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr'), div_le_iff₀ (sq_pos_of_pos hr')]
    refine hz.trans ?_
    rw [div_eq_mul_inv, mul_right_comm]
    exact (one_mul b⁻¹).symm.trans_le (mul_le_mul_of_nonneg_right
      (by nlinarith only [hr] : 1 ≤ 4*r^2) (inv_pos.mpr hb).le)
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem coefficient_record (a : E → ℝ) (hs : 0 < s) (hb : 0 < b) (hK : s*K ≤ 1)
    (hq : Flow.Bounded K ω.1) (hT : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (i : Side E) :
    coefficient G a b s k (View.record G s ω) i =
      if U G a s ω i ≤ b⁻¹ then
        (if k then U G a s ω i else -W G a s ω i) / (G.T ω.1 s ω.2 true i)^2 else 0 := by
  rw [coefficient, terminal_record G a hT, central_record G a hT, size_record G hT]
  split
  · next h =>
      obtain ⟨hw,hu⟩ := slope_order G a hs hK hq hT i
      apply clamp hb (hT i).1
      cases k
      · simpa only [Bool.false_eq_true, ite_false, abs_neg, abs_of_nonneg hw] using hu.trans h
      · simpa only [ite_true, abs_of_nonneg (hw.trans hu)] using h
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
