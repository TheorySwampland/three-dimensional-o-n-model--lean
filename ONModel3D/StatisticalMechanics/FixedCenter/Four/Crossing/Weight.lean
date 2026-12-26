module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Bessel
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Tangent

/-! Restricting a logarithmic tilt to the lifted sides expresses its
load by the sum of their terminal counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

open Likelihood (row row_nonneg)

def mask (S : Finset (Side E)) (a : ℝ) (i : Side E) : ℝ := if i ∈ S then a else 0

variable [Fintype E]

theorem load_eq (S : Finset (Side E)) (a : ℝ) (n : Flow (Side E)) :
    Arrow.load (mask S a) n = count S n * a := by
  rw [Arrow.load, count, sum_mul]
  simp only [mask, mul_ite, mul_zero, ← sum_filter]
  congr 1
  ext
  simp

theorem rows_le (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hon : ∀ i ∈ S, c i ≤ 4 * c' i ∧ c' i ≤ 4 * c i)
    (hoff : ∀ i ∉ S, c' i = c i) (n : Flow (Side E)) :
    (∏ i, row (step c) n i) ≤ Real.exp (count S n * Real.log 4) * ∏ i, row (step c') n i := by
  rw [← load_eq, Arrow.load, Real.exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => row_nonneg (step_nonneg hc) n i) fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa only [mask, ite_eq_left hi] using row_le hc hc' n i (hon i hi)
  simp [row, step, mask, hi, hoff i hi]

variable (u v : E → V)

theorem base_lower (h : Stretch S z k c k' c') (t : E → ℝ) (n : Flow (Side E)) :
    Chain.base u v k t n * Real.exp (count S n * (Real.log z - Real.log 4)) ≤
      Chain.base u v k' t n := by
  have hz : 0 < z := by linarith only [h.large]
  rw [← load_eq, Chain.base, ← one_mul (Arrow.load _ _), ← Arrow.atom_scale]
  refine Damage.atom_mono _ _ (Arrow.scale_nonneg h.hk _ _) (fun i => ?_) _ _
  by_cases hi : i ∈ S
  · simp only [Arrow.scale, mask, ite_eq_left hi, one_mul, Real.exp_sub, Real.exp_log hz,
      Real.exp_log (by norm_num : (0:ℝ) < 4)]
    exact le_trans (le_of_eq (by ring)) (h.on_k i hi).1
  simp [Arrow.scale, mask, hi, (h.off i hi).1]

theorem base_upper (h : Stretch S z k c k' c') (t : E → ℝ) (n : Flow (Side E)) :
    Chain.base u v k' t n ≤
      Chain.base u v k t n * Real.exp (count S n * (Real.log z + Real.log 4)) := by
  have hz : 0 < z := by linarith only [h.large]
  rw [← load_eq, Chain.base, Chain.base, ← one_mul (Arrow.load _ _), ← Arrow.atom_scale]
  refine Damage.atom_mono _ _ h.hk' (fun i => ?_) _ _
  by_cases hi : i ∈ S
  · simp only [Arrow.scale, mask, ite_eq_left hi, one_mul, Real.exp_add, Real.exp_log hz,
      Real.exp_log (by norm_num : (0:ℝ) < 4)]
    exact (h.on_k i hi).2.trans_eq (by ring)
  simp [Arrow.scale, mask, hi, (h.off i hi).1]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
