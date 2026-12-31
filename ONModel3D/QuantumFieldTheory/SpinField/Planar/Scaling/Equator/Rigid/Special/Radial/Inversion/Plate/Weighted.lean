module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Moment
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating the quadratic plate against a time profile is a
single spacetime test. Compact spatial support makes the resulting
scalar mass continuous in the time variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Scale

open MeasureTheory Passage
open scoped ContDiff

variable {q : ℝ} {w : Passage.Current}

theorem continuous_mass (hq : 0 < q) (hw : ∀ k, Continuous (w k)) :
    Continuous (mass q w) := by
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun t y => weight q y • w 0 (t,y)) (compact_weight hq).isCompact
    ((((smooth_weight q).continuous.comp continuous_snd).smul (hw 0)).continuousOn) ?_)
  intro t y _ hy
  rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]

theorem weighted (hq : 0 < q) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    ∃ h : Fin 3 → Test, ∀ w : Passage.Current, (∀ k, Continuous (w k)) →
      (∫ t, f t • mass q w t) = Passage.test h w := by
  let h : Fin 3 → Test := ![Test.prod f (weight q) hf (smooth_weight q) cf (compact_weight hq),0,0]
  refine ⟨h,fun w hw => ?_⟩
  have hi := continuous_test h hw
  rw [Passage.test,Measure.volume_eq_prod,integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change f t • mass q w t = ∫ y, ∑ k, ((h k).toFun (t,y) : ℂ) * w k (t,y)
  rw [mass,← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change f t • (weight q y • w 0 (t,y)) = ∑ k, ((h k).toFun (t,y) : ℂ) * w k (t,y)
  rw [Fin.sum_univ_three]
  change _ = ((f t * weight q y : ℝ) : ℂ) * _ + ((0:ℝ):ℂ) * _ + ((0:ℝ):ℂ) * _
  rw [Complex.ofReal_zero,zero_mul,zero_mul,add_zero,add_zero,← mul_smul,← Complex.coe_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Scale
end
