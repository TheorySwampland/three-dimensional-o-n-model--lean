module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Count

/-! Expand the two vertical interactions in succession, leaving each
leaf independent once its own counts are fixed. The center receives
both sets of counts, exactly as in stress/ring.md (4). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Sector (residual)
open Collision.Group (mix)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem left_mix (v w : I → ℝ) (p n s t h l : I → ℕ) :
    average g v w (marks p n s t h l) =
      mix v (fun c d => average g 0 w (marks (p+c) (n+d) (s+c) (t+d) h l)) := by
  let F (z : Triple I) := tilt w (z.1, z.2.2) * horizontal g z
  have hF : Continuous F := ((continuous_tilt w).comp
    (continuous_fst.prodMk continuous_snd.snd)).mul (continuous_horizontal g)
  have hz : Continuous (fun z : Triple I => z.1 / z.2.1) :=
    continuous_fst.div' continuous_snd.fst
  have he := integral_mix (law I) v hF hz (continuous_marks p n s t h l)
  change (∫ z, XY.re (marks p n s t h l z) * tilt v (z.1, z.2.1) * F z ∂law I) = _ at he
  rw [average, he, ← Group.mix_const_mul]
  refine congrArg (mix v) (funext fun c => funext fun d => ?_)
  simp only [average, marks_left, tilt_zero, mul_one, F]

theorem right_mix (w : I → ℝ) (p n s t h l : I → ℕ) :
    average g 0 w (marks p n s t h l) =
      mix w (fun a b => residual g 1 (p+a) (n+b) * residual g 1 s t * residual g 1 (h+a) (l+b)) := by
  have hz : Continuous (fun z : Triple I => z.1 / z.2.2) :=
    continuous_fst.div' continuous_snd.snd
  have he := integral_mix (law I) w (continuous_horizontal g) hz (continuous_marks p n s t h l)
  change (∫ z, XY.re (marks p n s t h l z) * tilt w (z.1, z.2.2) * horizontal g z ∂law I) = _ at he
  simp only [average, tilt_zero, mul_one, ← mul_assoc]
  rw [he, ← Group.mix_const_mul]
  refine congrArg (mix w) (funext fun a => funext fun b => ?_)
  rw [← marks_zero]
  simp only [average, marks_right, tilt_zero, mul_one, one_mul]

theorem reading_mix (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (p n s t h l : I → ℕ) :
    reading g v w hv hw p n s t h l =
      mix v (fun c d => mix w (fun a b => residual g 1 (p+c+a) (n+d+b) *
        residual g 1 (s+c) (t+d) * residual g 1 (h+a) (l+b))) := by
  rw [reading_eq, left_mix]
  exact congrArg (mix v) (funext fun c => funext fun d => right_mix g w _ _ _ _ _ _)

theorem vacuum_mix (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    vacuum (star g v w hv hw) 1 / vacuum g 1 ^ 3 =
      mix v (fun c d => mix w (fun a b => residual g 1 (c+a) (d+b) *
        residual g 1 c d * residual g 1 a b)) := by
  have hz : layers (0 : I → ℕ) 0 0 = 0 := by
    funext x
    rcases x with ⟨_ | (_ | _), i⟩ <;> rfl
  simpa only [reading, hz, Sector.residual_zero, mul_one, zero_add] using
    reading_mix g v w hv hw 0 0 0 0 0 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
