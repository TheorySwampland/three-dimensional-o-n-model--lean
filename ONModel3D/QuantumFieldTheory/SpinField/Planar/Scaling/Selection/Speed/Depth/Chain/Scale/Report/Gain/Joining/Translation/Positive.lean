module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Restore
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! On the real slice the normalized analytic cylinder is the expectation in the positive weighted trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : Tilt A} {t : ℝ}

def weight (T : Tilt A) (t : ℝ) (w : Site → A) := (T.raw ∅ w t).re

def Positive (T : Tilt A) (t : ℝ) : Prop :=
  ∀ x ∈ T.zone, ∀ a, (T.u x a t).im = 0 ∧ 0 < (1 + T.u x a t).re

theorem weight_support (T : Tilt A) (t : ℝ) : DependsOn (weight T t) (↑T.zone : Set Site) := by
  intro w w' h
  have he : T.raw ∅ w = T.raw ∅ w' := T.raw_support ∅ (by simpa only [sdiff_empty] using h)
  rw [weight,weight,he]

theorem Positive.product (h : Positive T t) (w : Site → A) :
    T.raw ∅ w t = ↑(∏ x ∈ T.zone, (1+T.u x (w x) t).re) := by
  rw [Tilt.raw,sdiff_empty,Complex.ofReal_prod]
  refine prod_congr rfl fun x hx => ?_
  apply Complex.ext
  · rfl
  simp [(h x hx (w x)).1]

theorem Positive.real (h : Positive T t) (w : Site → A) :
    T.raw ∅ w t = (weight T t w:ℂ) := by
  rw [weight,h.product,Complex.ofReal_re]

theorem Positive.pos (h : Positive T t) (w : Site → A) : 0 < weight T t w := by
  rw [weight,h.product,Complex.ofReal_re]
  exact prod_pos fun x hx => (h x hx _).2

def weighted (p : Letters A) (g f : Test A) := expect p (g*f) / expect p g

theorem Positive.mean (h : Positive T t) (f : Test A) :
    (T.mean ∅ f t).re = weighted T.base (weight T t) f := by
  have he : T.partition t = (expect T.base (weight T t):ℂ) := by
    simp only [Tilt.partition,scan,h.real,integral_complex_ofReal,expect]
  have hg (w : Site → A) : (f w:ℂ) * T.pay ∅ w t =
      ((weight T t w * f w / expect T.base (weight T t):ℝ):ℂ) := by
    rw [Tilt.pay,h.real,he,Complex.ofReal_div,Complex.ofReal_mul,← mul_div_assoc,mul_comm (f w:ℂ)]
  simp only [Tilt.mean,scan,hg,integral_complex_ofReal,Complex.ofReal_re,integral_div,
    weighted,expect,Pi.mul_apply]

theorem Positive.tilted (h : Positive T t) (p : Letters A) (f : Test A) :
    (∫ w, f w ∂p.toMeasure.tilted (fun w => Real.log (weight T t w))) =
      weighted p (weight T t) f := by
  rw [integral_tilted]
  simp only [Real.exp_log (h.pos _),smul_eq_mul,div_mul_eq_mul_div,integral_div,weighted,expect,
    Pi.mul_apply]

theorem map_tilt {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) {Y : Ω → Ω'} (hy : Measurable Y) {g : Ω' → ℝ} (hg : Measurable g) :
    (μ.tilted (g ∘ Y)).map Y = (μ.map Y).tilted g := by
  ext s hs
  rw [Measure.map_apply hy hs,Measure.tilted,Measure.tilted,withDensity_apply _ (hy hs),
    withDensity_apply _ hs,integral_map hy.aemeasurable hg.exp.aestronglyMeasurable,
    setLIntegral_map hs (hg.exp.div_const _).ennreal_ofReal hy]
  rfl

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

theorem Positive.partition (h : Positive T t) (p : Letters A) : 0 < expect p (weight T t) := by
  rw [expect,integral_pos_iff_support_of_nonneg (fun w => (h.pos w).le)
    (Carrier.Spin.word_integrable (weight_support T t) _)]
  have he : Function.support (weight T t) = Set.univ := Set.eq_univ_of_forall fun w =>
    (h.pos w).ne'
  rw [he,measure_univ]
  exact one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
