module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Weight

/-! Two-sided comparison of individual terminal weights, including
the factors for the interior arrows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

open Likelihood (row row_nonneg normal_eq)

variable [Fintype E] (u v : E → V)

theorem normal_lower (h : Stretch S z k c k' c') (t : E → ℝ) (n : Flow (Side E)) :
    Chain.normal u v k (step c) t n * Real.exp (count S n * (Real.log z - 2 * Real.log 4)) ≤
      Chain.normal u v k' (step c') t n := by
  have hr := rows_le h.hc h.hc' h.on_c (fun i hi => (h.off i hi).2) n
  have hb := mul_le_mul_of_nonneg_left hr (Chain.base_nonneg u v h.hk t n)
  have hp := prod_nonneg (s := univ) fun i _ => row_nonneg (step_nonneg h.hc') n i
  rw [normal_eq, normal_eq]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (base_lower u v h t n) hp)
  rw [show count S n * (Real.log z - Real.log 4) =
    count S n * Real.log 4 + count S n * (Real.log z - 2 * Real.log 4) by ring, Real.exp_add]
  ring

theorem normal_upper (h : Stretch S z k c k' c') (t : E → ℝ) (n : Flow (Side E)) :
    Chain.normal u v k' (step c') t n ≤
      Chain.normal u v k (step c) t n * Real.exp (count S n * (Real.log z + 2 * Real.log 4)) := by
  have hr := rows_le h.hc' h.hc (S := S) (fun i hi => (h.on_c i hi).symm)
    (fun i hi => (h.off i hi).2.symm) n
  have hb := mul_nonneg (Chain.base_nonneg u v h.hk t n)
    (Real.exp_pos (count S n * (Real.log z + Real.log 4))).le
  have hp := prod_nonneg (s := univ) fun i _ => row_nonneg (step_nonneg h.hc') n i
  rw [normal_eq, normal_eq]
  refine (mul_le_mul (base_upper u v h t n) hr hp hb).trans_eq ?_
  rw [show count S n * (Real.log z + 2 * Real.log 4) =
    count S n * Real.log 4 + count S n * (Real.log z + Real.log 4) by ring, Real.exp_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
