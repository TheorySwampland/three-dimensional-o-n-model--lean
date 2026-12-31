module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Exponential

/-! Continuity of the covariance of two even exponentials at a common Gaussian tail scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {σ : ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {Z W : ℕ → Lp ℝ 2 Q.toMeasure}

def covariance (X Y : Lp ℝ 2 Q.toMeasure) : ℝ :=
  (∫ w, Real.cosh (X w) * Real.cosh (Y w) ∂Q.toMeasure) -
    (∫ w, Real.cosh (X w) ∂Q.toMeasure) * (∫ w, Real.cosh (Y w) ∂Q.toMeasure)

theorem inner_eq (X Y : Lp ℝ 2 Q.toMeasure) :
    ⟪X,Y⟫_ℝ = ∫ w, X w * Y w ∂Q.toMeasure := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun w => Real.inner_apply (X w) (Y w))

theorem cosh_mem (hσ : 0 < σ) (hx : Tame Q.toMeasure rate σ X) :
    MemLp (fun w => Real.cosh (X w)) 2 Q.toMeasure :=
  (Lp.memLp (image hσ X hx)).ae_eq (image_ae hσ hx)

theorem covariance_limit (hσ : 0 < σ)
    (hz : ∀ n, Tame Q.toMeasure rate σ (Z n)) (hw : ∀ n, Tame Q.toMeasure rate σ (W n))
    (h₁ : Tendsto Z atTop (𝓝 X)) (h₂ : Tendsto W atTop (𝓝 Y)) :
    Tendsto (fun n => covariance (Z n) (W n)) atTop (𝓝 (covariance X Y)) := by
  have hc : MemLp (fun _ => (1:ℝ)) 2 Q.toMeasure := memLp_const 1
  let v := hc.toLp _
  have hm (U : Lp ℝ 2 Q.toMeasure) (hu : Tame Q.toMeasure rate σ U) :
      ⟪v,image hσ U hu⟫_ℝ = ∫ w, Real.cosh (U w) ∂Q.toMeasure := by
    rw [inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hc.coeFn_toLp,image_ae hσ hu] with w h h'
    change hc.toLp _ w * _ = _
    rw [h,h',one_mul]
  have he (U V : Lp ℝ 2 Q.toMeasure)
      (hu : Tame Q.toMeasure rate σ U) (hv : Tame Q.toMeasure rate σ V) :
      ⟪image hσ U hu,image hσ V hv⟫_ℝ - ⟪v,image hσ U hu⟫_ℝ * ⟪v,image hσ V hv⟫_ℝ =
        covariance U V := by
    rw [hm,hm,inner_eq,covariance]
    refine congrArg (· - _) (integral_congr_ae ?_)
    filter_upwards [image_ae hσ hu,image_ae hσ hv] with w h h'
    rw [h,h']
  have hf := image_limit hσ hz (tame_limit hz h₁) h₁
  have hg := image_limit hσ hw (tame_limit hw h₂) h₂
  have h := (hf.inner (𝕜 := ℝ) hg).sub (((tendsto_const_nhds (x := v)).inner
    (𝕜 := ℝ) hf).mul ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hg))
  simpa only [he] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
