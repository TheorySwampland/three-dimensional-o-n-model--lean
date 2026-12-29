module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Derivative

/-! Differentiation of a bounded aperture profile in logarithmic time.
Only the moving endpoint requires continuity. The power-law support
keeps every other argument in the interval of boundedness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open MeasureTheory Set
open Potential.Power (law support probability read hasDerivAt_read)

def mix (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f (Real.exp x * z) ∂law p

variable {p B C x : ℝ} {f : ℝ → ℝ}

theorem mix_integrable (hp : 0 < p) (hm : Measurable f)
    (hb : ∀ y ∈ Ioc 0 B, |f y| ≤ C) (hx : Real.exp x ≤ B) :
    Integrable (fun z => f (Real.exp x * z)) (law p) := by
  let _ := probability hp
  refine (integrable_const C).mono'
    (hm.comp (measurable_id.const_mul (Real.exp x))).aestronglyMeasurable ?_
  filter_upwards [support p] with z hz
  rw [Real.norm_eq_abs]
  exact hb _ ⟨mul_pos (Real.exp_pos x) hz.1,
    (mul_le_of_le_one_right (Real.exp_pos x).le hz.2).trans hx⟩

theorem mix_hasDerivAt (hp : 0 < p) (hm : Measurable f)
    (hb : ∀ y ∈ Ioc 0 B, |f y| ≤ C) (hx : Real.exp x < B)
    (hc : ContinuousAt f (Real.exp x)) :
    HasDerivAt (mix p f) (p * (f (Real.exp x) - mix p f x)) x :=
  hasDerivAt_read hp hm hc (mix_integrable hp hm hb hx.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
