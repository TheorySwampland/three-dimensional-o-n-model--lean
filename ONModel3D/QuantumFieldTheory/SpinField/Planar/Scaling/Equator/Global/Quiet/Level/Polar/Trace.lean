module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Action
import Mathlib.Tactic.Positivity

/-! A single sequence of bounded trace actions approximates a given
real multiple of the limiting plane reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Filter MeasureTheory Real
open Recovery.Plane (space)
open scoped Topology

variable {Q : FieldLaw 2} {Y : ℕ → Lp ℝ 2 Q.toMeasure} {X : Lp ℝ 2 Q.toMeasure} {σ : ℝ}

theorem clipped_tendsto (hσ : 0 < σ) (h : ∀ n, Tame Q.toMeasure rate σ (Y n))
    (hy : Tendsto Y atTop (𝓝 X)) :
    Tendsto (fun n : ℕ => clipped (show 0 ≤ (n:ℝ)+1 by positivity) (Y n)) atTop (𝓝 X) := by
  let Z := fun n : ℕ => clipped (show 0 ≤ (n:ℝ)+1 by positivity) (Y n)
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hv := ((tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul
    (exp (σ^2/(2*rate)))).const_mul 4
  rw [mul_zero,mul_zero] at hv
  have he : Tendsto (fun n => Z n - Y n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hv
    simpa only [Z,sub_eq_add_neg,exp_add,Function.comp_apply] using
      clipped_error (show 0 ≤ (n:ℝ)+1 by positivity) hσ (h n)
  simpa only [zero_add,sub_add_cancel,Z] using he.add hy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}

theorem clip_action {l : ℝ} (hl : 0 < l) (hX : RayAction M j X) (T : ℝ) :
    TraceAction M j l (fun w => clip l (T * X w)) := by
  have hc : Continuous (fun x => clip l (T * x)) :=
    (clip_lip l).continuous.comp (continuous_const.mul continuous_id)
  refine hX hc (show 0 < |T|+1 by positivity) hl ?_ (fun _ => clip_bound hl.le _)
  intro y x
  have hh := (clip_lip l).dist_le_mul (T*y) (T*x)
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← mul_sub,abs_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

theorem trace_sequence (hσ : 0 < σ) (h : ∀ n, Tame Q.toMeasure rate σ (Y n))
    (hy : Tendsto Y atTop (𝓝 X)) (hY : ∀ n, RayAction M j (Y n)) (T : ℝ) :
    ∃ (τ : ℝ) (c : ℕ → ℝ) (Z : ℕ → Field 2 → ℝ) (hZ : ∀ n, TraceAction M j (c n) (Z n)),
      0 < τ ∧ (∀ n, Tame Q.toMeasure rate τ (Dyson.reading (hZ n))) ∧
      Tendsto (fun n => Dyson.reading (hZ n)) atTop (𝓝 (T • X)) := by
  let b := fun n : ℕ => (n:ℝ)+1
  have hb (n : ℕ) : 0 < b n := by dsimp only [b]; positivity
  let Z := fun n w => clip (b n) (T * Y n w)
  have hZ (n : ℕ) : TraceAction M j (b n) (Z n) := clip_action (hb n) (hY n) T
  have he (n : ℕ) : Dyson.reading (hZ n) = clipped (hb n).le (T • Y n) := by
    apply Lp.ext
    refine (Dyson.reading_ae (hZ n)).trans ?_
    exact (((clipped_ae (hb n).le (T • Y n)).trans
      ((Lp.coeFn_smul T (Y n)).fun_comp (clip (b n))))).symm
  have ht : 0 < (|T|+1)*σ := by positivity
  refine ⟨_,b,Z,hZ,ht,fun n => ?_,?_⟩
  · rw [he]
    exact clipped_tame _ (tame_scale (h n) T)
  · exact (clipped_tendsto ht (fun n => tame_scale (h n) T) (hy.const_smul T)).congr fun n =>
      (he n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
