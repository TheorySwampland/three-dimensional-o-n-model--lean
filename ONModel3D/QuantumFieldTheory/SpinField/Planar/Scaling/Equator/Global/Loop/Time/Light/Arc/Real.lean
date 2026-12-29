module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Defect
import Mathlib.Analysis.Calculus.MeanValue

/-! # A boundary defect from an estimate of the first derivatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter Set Complex
open scoped Topology

theorem of_derivative {ι : Type*} {l : Filter ι} {f g : ι → ℂ → ℂ} {d : ℝ}
    (hd : 0 < d) (hf : ∀ i, Differentiable ℂ (f i)) (hg : ∀ i, Differentiable ℂ (g i))
    (hc : ∀ᶠ i in l, f i 0 = g i 0)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ d →
      ‖deriv (f i) x + deriv (g i) (-(x:ℂ))‖ ≤ ε) :
    Defect l f g d := by
  intro ε hε
  filter_upwards [hc,he ε hε] with i hi he' x hx
  let u (y : ℝ) := f i y - g i (-(y:ℂ))
  let v (y : ℝ) := deriv (f i) y + deriv (g i) (-(y:ℂ))
  have hv (y : ℝ) : HasDerivAt u (v y) y := by
    have hl := ((hf i) y).hasDerivAt.comp_ofReal
    have hr : HasDerivAt (fun z : ℝ => g i (-(z:ℂ))) (-deriv (g i) (-(y:ℂ))) y := by
      have hk := ((hg i) ((-y:ℝ):ℂ)).hasDerivAt.comp_ofReal.scomp y (hasDerivAt_id' y).neg
      simpa only [Function.comp_def,ofReal_neg,neg_smul,one_smul] using hk
    simpa only [u,v,Pi.sub_def,sub_neg_eq_add] using hl.sub hr
  have hz : (0:ℝ) ∈ Icc (-d) d := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  have hb := (convex_Icc (-d) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := v) (fun y _ => (hv y).hasDerivWithinAt)
    (fun y hy => he' y (abs_le.mpr hy)) hz (abs_le.mp hx)
  simpa only [u,ofReal_zero,neg_zero,hi,sub_self,sub_zero,Real.norm_eq_abs] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
