module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Slab
import Mathlib.Tactic.Positivity

/-! Smooth windows whose linear readings converge in the second
norm have convergent exponentials in that norm as well. We use a
single exponential tail scale for the bounded sequence of energies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace

open Critical Filter MeasureTheory Real
open scoped Topology

variable {Δ c : ℝ} {Q : FieldLaw 2} {X : Lp ℝ 2 Q.toMeasure}

theorem reading_add (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (f g : RealTest) : reading hu (f+g) = reading hu f + reading hu g := by
  apply sub_eq_iff_eq_add'.mp
  rw [reading_sub,add_sub_cancel_left]

theorem exp_limit (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    {f : ℕ → RealTest} (hf : ∀ n, Collision.Window (f n))
    (ht : Tendsto (fun n => reading hu (f n)) atTop (𝓝 X)) :
    (∀ n, MemLp (fun w => exp (value c (f n) w)) 2 Q.toMeasure) ∧
    Tendsto (fun n => ∫ w, (exp (value c (f n) w) - exp (X w))^2 ∂Q.toMeasure) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ w, exp (value c (f n) w + value c (f n) w) ∂Q.toMeasure) atTop
      (𝓝 (∫ w, exp (X w + X w) ∂Q.toMeasure)) := by
  obtain ⟨B,hB⟩ := ht.isCompact_insert_range.isBounded.exists_norm_le
  let σ := |B|+1
  have hσ : 0 < σ := by unfold σ; positivity
  have hY (n) : Tame Q.toMeasure rate σ (value c (f n)) := by
    apply window_tame hu hr hσ (hf n)
    rw [← reading_sq hu]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hB _ (Set.mem_insert_of_mem _ (Set.mem_range_self n))).trans
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) _
  have hX : Tame Q.toMeasure rate σ X := by
    obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    refine Tame.limit (Z := fun n => value c (f (j n))) (fun n => hY _) (Lp.aestronglyMeasurable X) ?_
    filter_upwards [hj,ae_all_iff.mpr fun n => reading_ae hu (f (j n))] with w h₁ h₂
    exact h₁.congr h₂
  have hm (n) := (hY n).exp_mem rate_pos hσ
  have hx := hX.exp_mem rate_pos hσ
  let d := fun n => ‖reading hu (f n) - X‖ + 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [zero_add] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (hd.const_mul (4:ℝ)).mul_const (exp (4*(σ^2/(2*rate))))
  rw [mul_zero,zero_mul] at hl
  have he : Tendsto (fun n => ∫ w, (exp (value c (f n) w) - exp (X w))^2 ∂Q.toMeasure)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hl
    refine Tame.compare rate_pos hσ (hY n) hX ((value_mem hu _).sub (Lp.memLp X))
      (show 0 < d n by unfold d; positivity) ?_
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg (reading hu (f n)-X))
      (le_add_of_nonneg_right (by positivity)) 2)
    rw [norm_sq_sub_eq]
    refine integral_congr_ae ?_
    filter_upwards [reading_ae hu (f n)] with w hw
    rw [hw]
  refine ⟨hm,he,?_⟩
  have hv : Tendsto (fun n => lift (hm n)) atTop (𝓝 (lift hx)) := by
    have hh := he.sqrt
    rw [Real.sqrt_zero] at hh
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (hh.congr fun n => ?_)
    erw [lift_sub,← lift_norm_sq ((hm n).sub hx),Real.sqrt_sq (norm_nonneg _)]
  have hh := hv.norm.pow 2
  simp only [lift_norm_sq] at hh
  simp only [sq,← exp_add] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace
