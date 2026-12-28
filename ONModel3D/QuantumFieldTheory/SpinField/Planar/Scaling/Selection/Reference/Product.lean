module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt
import Mathlib.Tactic.Linarith

/-! The total squared linear response controls the passage from the
partition polynomial to an actual moment generating function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt

open MeasureTheory Real Finset

private theorem local_bound {x : ℝ} (hx : x ^ 2 ≤ 1 / 4) :
    0 < 1 + x ∧ exp x ≤ exp (2 * x ^ 2) * (1 + x) := by
  have hl : 0 ≤ x + 1/2 := by nlinarith [sq_nonneg (x + 1/2)]
  have hp : 0 < 1 + x := by linarith
  have hlog : x - 2 * x ^ 2 ≤ log (1 + x) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hp)
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_sub (1+x) 1, mul_one, mul_inv_cancel₀ hp.ne']
    nlinarith only [mul_nonneg (sq_nonneg x) hl]
  refine ⟨hp, ?_⟩
  calc exp x = exp (2 * x ^ 2 + (x - 2 * x ^ 2)) := by rw [add_sub_cancel]
       _ ≤ exp (2 * x ^ 2 + log (1 + x)) := exp_le_exp.mpr (by linarith only [hlog])
       _ = _ := by rw [exp_add, exp_log hp]

/-- The estimate is independent of the number of cells. -/
theorem sandwich {I : Type*} [Fintype I] {d : ℝ} {X : I → ℝ}
    (hs : ∑ i, X i ^ 2 ≤ d) (hd : d ≤ 1/4) :
    (∏ i, (1 + X i)) ≤ exp (∑ i, X i) ∧
      exp (∑ i, X i) ≤ exp (2*d) * ∏ i, (1 + X i) := by
  have hh (i : I) := local_bound (x := X i)
    ((single_le_sum (f := fun j => X j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans (hs.trans hd))
  rw [exp_sum]
  refine ⟨prod_le_prod₀ (fun i _ => (hh i).1.le)
    (fun i _ => (add_comm 1 (X i)).le.trans (add_one_le_exp _)), ?_⟩
  refine (prod_le_prod₀ (fun i _ => (exp_pos (X i)).le) (fun i _ => (hh i).2)).trans ?_
  rw [prod_mul_distrib, ← exp_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hs]))
    (prod_nonneg fun i _ => (hh i).1.le)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] (T : Tilt Ω)

/-- Integrate the samplewise estimate under the true base probability
and divide by the same strictly positive zero-source partition. -/
theorem compare {f : SpinTest 2} {d : ℝ} (hd : d ≤ 1/4)
    (hs : ∀ x, ∑ i, T.increment x f i ^ 2 ≤ d) :
    T.ratio f ≤ (∫ ω, exp (ω f) ∂T.law.toMeasure) ∧
      (∫ ω, exp (ω f) ∂T.law.toMeasure) ≤ exp (2*d) * T.ratio f := by
  let F (x : Ω) := exp (T.observable x f) * T.density x
  have hc : Continuous F :=
    ((continuous_eval_const f).comp T.continuous_observable).rexp.mul T.continuous_density
  have hi := hc.integrable_of_hasCompactSupport (μ := T.base.toMeasure) (.of_compactSpace _)
  have hj := (T.continuous_product f).integrable_of_hasCompactSupport (μ := T.base.toMeasure)
    (.of_compactSpace _)
  have he (x : Ω) : T.product f x ≤ F x ∧ F x ≤ exp (2*d) * T.product f x := by
    unfold F
    rw [T.product_eq, T.observable_apply, ← mul_assoc]
    have hb := sandwich (hs x) hd
    exact ⟨mul_le_mul_of_nonneg_right hb.1 (T.density_pos x).le,
      mul_le_mul_of_nonneg_right hb.2 (T.density_pos x).le⟩
  rw [T.integral_exp, ratio, partition, ← mul_div_assoc, ← integral_const_mul]
  exact ⟨div_le_div_of_nonneg_right (integral_mono hj hi fun x => (he x).1) T.partition_pos.le,
    div_le_div_of_nonneg_right (integral_mono hi (hj.const_mul _) fun x => (he x).2)
      T.partition_pos.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt
