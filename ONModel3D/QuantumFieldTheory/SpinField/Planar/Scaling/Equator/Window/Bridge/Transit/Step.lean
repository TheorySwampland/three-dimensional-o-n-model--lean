module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Penalty
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The clock in a bounded-overlap family of cubes. Restoring
all omitted penalties simultaneously leaves a single Laplace
transform at half the parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory Finset Filter
open NonGaussian.Relative (Clock)
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Clock Ω} {U : Finset Site} {s : Finset ι} {V : ι → Finset Site}
    {x t L : ℝ}

theorem overlap (F : Clock Ω) (hv : ∀ j ∈ s, V j ⊆ U)
    (hl : ∀ i ∈ U, ((s.filter fun j => i ∈ V j).card:ℝ) ≤ L) (h : Ω) :
    ∑ j ∈ s, F.spent (V j) h ≤ L * F.spent U h := by
  have he (j) (hj : j ∈ s) :
      F.spent (V j) h = ∑ i ∈ U, if i ∈ V j then F.w i h else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hv j hj)]
    rfl
  rw [sum_congr rfl he,sum_comm,Clock.spent,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hl i hi) (F.bound i h).1

theorem slope (t x : ℝ) :
    t * (x * Real.exp (-(t*x))) ≤ 2 * Real.exp (-(t/2*x)) := by
  have he := Real.add_one_le_exp (t*x/2)
  have hh : t*x ≤ 2 * Real.exp (t*x/2) := by linarith only [he]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem marked_sum (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω)
    (hv : ∀ j ∈ s, V j ⊆ U)
    (hl : ∀ i ∈ U, ((s.filter fun j => i ∈ V j).card:ℝ) ≤ L)
    (hL : 0 ≤ L) (ht : 0 < t) :
    ∑ j ∈ s, marked μ F U (V j) t ≤ 2 * L / t * laplace μ F U (t/2) := by
  let f := fun j h => F.spent (V j) h * weight F U t h
  have hi (j) (_ : j ∈ s) : Integrable (f j) μ := marked_integrable μ F U _ ht.le
  unfold marked laplace
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hi)
    ((weight_integrable _ _ _ (half_pos ht).le).const_mul _) (fun h => ?_)
  simp only [f]
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (overlap F hv hl h) (weight_pos ..).le).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀' ht]
  exact (show t*(L*F.spent U h*weight F U t h) =
    L*(t*(F.spent U h*weight F U t h)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left (slope t (F.spent U h)) hL).trans_eq
      (by unfold weight; ring))

theorem penalty_sum (μ : Measure Ω) [IsFiniteMeasure μ] (F : Clock Ω)
    (hv : ∀ j ∈ s, V j ⊆ U)
    (hl : ∀ i ∈ U, ((s.filter fun j => i ∈ V j).card:ℝ) ≤ L)
    (hL : 0 ≤ L) (ht : 0 < t) (m : ℕ) {M : ℝ}
    (hm : ∀ j ∈ s, F.power μ (V j) (m+1) ≤ M) :
    ∑ j ∈ s, marked μ F (U \ V j) (V j) t ≤
      Real.exp 1 * (2*L/t * laplace μ F U (t/2)) + t^m * (s.card * M) := by
  refine (sum_le_sum (s := s) fun j hj => restore μ F (hv j hj) ht.le m).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hu := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hu
  exact add_le_add (mul_le_mul_of_nonneg_left (marked_sum μ F hv hl hL ht) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hu (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
