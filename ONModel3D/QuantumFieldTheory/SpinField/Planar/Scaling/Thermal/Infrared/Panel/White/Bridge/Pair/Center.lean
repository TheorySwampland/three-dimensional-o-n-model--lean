module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-! A bounded conditional mean version for every joint reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair

open MeasureTheory Filter
open Stress.Fixed.Gap.Report (Test)

theorem center {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Ω → ℝ}
    (hm : m ≤ m₀) (hf : Test F 1) :
    ∃ q : Ω → ℝ, Test q 1 ∧ Measurable[m] q ∧
      ∀ g : Ω → ℝ, Test g 1 → Measurable[m] g →
        (∫ x, g x * F x ∂Q) = ∫ x, g x * q x ∂Q := by
  let f := Q[F | m]
  have hme : Measurable[m] f := stronglyMeasurable_condExp.measurable
  have hl := condExp_mono (m := m) (integrable_const (μ := Q) (-1:ℝ)) (hf.integrable Q)
    (ae_of_all Q fun x => (abs_le.mp (hf.2 x)).1)
  have hu := condExp_mono (m := m) (hf.integrable Q) (integrable_const (μ := Q) (1:ℝ))
    (ae_of_all Q fun x => (abs_le.mp (hf.2 x)).2)

  let q := fun x => max (-1) (min 1 (f x))
  have hq : Measurable[m] q := measurable_const.max (measurable_const.min hme)
  have he : f =ᵐ[Q] q := by
    filter_upwards [hl,hu] with x hx hy
    have h₁ : (-1:ℝ) ≤ f x := (congrFun (condExp_const (μ := Q) hm (-1:ℝ)) x).ge.trans hx
    have h₂ : f x ≤ 1 := hy.trans (congrFun (condExp_const (μ := Q) hm (1:ℝ)) x).le
    change f x = max (-1) (min 1 (f x))
    rw [min_eq_right h₂,max_eq_right h₁]
  refine ⟨q,⟨hq.mono hm le_rfl,fun x => abs_le.mpr ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩⟩,hq,?_⟩
  intro g hg hu
  have hi : Integrable (g * F) Q := (hg.mul hf).integrable Q
  exact (integral_condExp hm (f := g * F) (μ := Q)).symm.trans
    (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hu.stronglyMeasurable hi
      (hf.integrable Q)).trans ((Filter.EventuallyEq.rfl.mul he))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair
