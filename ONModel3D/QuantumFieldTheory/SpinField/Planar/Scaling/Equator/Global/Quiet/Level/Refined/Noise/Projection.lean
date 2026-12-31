module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Noise.Exponential
import Mathlib.Tactic.Positivity

/-! Projection contracts both the single and the mixed difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Noise

open Critical Filter MeasureTheory Real
variable {Q : FieldLaw 2} {σ s t : ℝ} {X Y U V : Field 2 → ℝ}

theorem Fits.project (a : Fits Q.toMeasure σ s t X Y U V) (hσ : 0 < σ)
    (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure)
    (hy : MemLp (fun z => exp (Y z)) 2 Q.toMeasure)
    (hu : MemLp (fun z => exp (U z)) 2 Q.toMeasure)
    (hv : MemLp (fun z => exp (V z)) 2 Q.toMeasure) :
    ‖(expVector hx-expVector hy)-(expVector hu-expVector hv)‖ ≤ cost σ * (s*t) := by
  apply le_of_sq_le_sq _ (mul_nonneg (cost_pos _).le (by positivity))
  unfold expVector
  rw [← map_sub,← map_sub,← map_sub,lift_sub hx hy,lift_sub hu hv,lift_sub]
  exact (project_norm_le _).trans (a.error hσ hs hs' ht ht')

theorem single (a : Tame Q.toMeasure rate σ Y) (b : Tame Q.toMeasure rate (s*σ) (X-Y))
    (hσ : 0 < σ) (hs : 0 < s) (hs' : s ≤ 1)
    (hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure)
    (hy : MemLp (fun z => exp (Y z)) 2 Q.toMeasure) :
    ‖expVector hx-expVector hy‖ ≤ cost σ*s := by
  have hf : Fits Q.toMeasure σ s 1 X Y Y Y := by
    refine ⟨a,b,?_,?_⟩
    · rw [sub_self]
      refine ⟨aestronglyMeasurable_const,?_,?_⟩
      · simp
      simp
    rwa [sub_self,sub_zero,mul_one]
  simpa only [sub_self,sub_zero,mul_one] using hf.project hσ hs hs' one_pos le_rfl hx hy hy hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Noise
