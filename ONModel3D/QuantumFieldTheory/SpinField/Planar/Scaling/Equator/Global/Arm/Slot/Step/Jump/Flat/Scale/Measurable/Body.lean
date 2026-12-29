module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Definition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Measurable marks may change the opening, inclination, length, lower intercept,
and the location of the reading in a single observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Measure

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {X : Type*} [MeasurableSpace X]

private theorem body_graph {b r N t : X → ℝ} (hb : Measurable b) (hr : Measurable r)
    (hN : Measurable N) (ht : Measurable t) :
    MeasurableSet {p : X × ℂ | p.2 ∈ Pose.body (b p.1) (N p.1) (t p.1) (r p.1)} := by
  have hx : Measurable (fun p : X × ℂ => p.2.re) := Complex.measurable_re.comp measurable_snd
  have hy : Measurable (fun p : X × ℂ => p.2.im) := Complex.measurable_im.comp measurable_snd
  have hβ : Measurable (fun p : X × ℂ => b p.1) := hb.comp measurable_fst
  have hθ : Measurable (fun p : X × ℂ => t p.1) := ht.comp measurable_fst
  have hd := hθ.sub hβ
  have hm : Measurable (fun p : X × ℂ => tan (t p.1-b p.1)) := by
    simp only [tan_eq_sin_div_cos]
    exact (measurable_sin.comp hd).div (measurable_cos.comp hd)
  have hn : Measurable (fun p : X × ℂ => tan (t p.1)) := by
    simp only [tan_eq_sin_div_cos]
    exact (measurable_sin.comp hθ).div (measurable_cos.comp hθ)
  exact (measurableSet_lt ((hr.comp measurable_fst).neg.sub (hm.mul hy)) hx).inter
    (((measurableSet_lt hy measurable_const).union ((measurableSet_lt hy (hx.mul hn)).inter
      (measurableSet_lt ((hy.mul (measurable_cos.comp hd)).sub (hx.mul (measurable_sin.comp hd)))
        ((hN.comp measurable_fst).mul (measurable_sin.comp hβ))))).inter
        (measurableSet_eq_fun hy measurable_const).compl)

theorem pose (S : Finset Sweep.Site → ℝ) {b r N t l : X → ℝ}
    (hb : Measurable b) (hr : Measurable r) (hN : Measurable N)
    (ht : Measurable t) (hl : Measurable l) :
    Measurable (fun x => Pose.H S (b x) (r x) (N x) (t x) (l x)) :=
  measurable_inside S (K := fun x => Pose.body (b x) (N x) (t x) (r x))
    (body_graph hb hr hN ht) (Complex.measurableEquivRealProd.symm.measurable.comp
      ((hl.mul (measurable_cos.comp ht)).prodMk (hl.mul (measurable_sin.comp ht))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Measure
end
