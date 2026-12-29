module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Square.Point
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-! Integrating the point estimate keeps the loss on the input side.
The score and the output test are only assumed measurable and bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare

open MeasureTheory
open scoped Real

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ρ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {p q : X → Y → ℝ}
    {D g : X → ℝ} {u : Y → ℝ} {A : ℝ}

theorem square (hp : Continuous p.uncurry) (hq : Continuous q.uncurry)
    (hn : ∀ x y, 0 ≤ p x y) (hl : ∀ x y, 1/2 ≤ q x y) (hh : ∀ x y, q x y ≤ 3/2)
    (hD : Continuous D) (hd : ∀ x, (∫ y, (√(p x y) - √(q x y))^2 ∂ν.toMeasure) ≤ D x)
    (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2) (hu : Measurable u) (hu' : ∀ y, |u y| ≤ 2)
    (hA : ∀ y, |∫ x, g x * q x y ∂ρ.toMeasure| ≤ A) :
    (∫ x, ∫ y, (2*g x*u y - (u y)^2)*p x y ∂ν.toMeasure ∂ρ.toMeasure) ≤
      256 * (A^2 + (∫ x, g x^2 * D x ∂ρ.toMeasure) +
        (∫ x, g x^2 ∂ρ.toMeasure) * (∫ x, D x ∂ρ.toMeasure)) := by
  let d (x : X) (y : Y) := (√(p x y) - √(q x y))^2
  have hc : Continuous d.uncurry := (hp.sqrt.sub hq.sqrt).pow 2
  have hi : Integrable d.uncurry (ρ.toMeasure.prod ν.toMeasure) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Integrable (Function.uncurry fun x y => g x^2 * d x y)
      (ρ.toMeasure.prod ν.toMeasure) :=
    masked ((hg.comp measurable_fst).pow_const 2) (square_bound fun z => hg' z.1) hc
  have hs : Integrable (Function.uncurry fun x y => (2*g x*u y - (u y)^2) * p x y)
      (ρ.toMeasure.prod ν.toMeasure) :=
    masked (((measurable_const.mul (hg.comp measurable_fst)).mul (hu.comp measurable_snd)).sub
      ((hu.comp measurable_snd).pow_const 2)) (fun z => score_bound hg' (hu' z.2) z.1) hp
  let V := ∫ x, g x^2 ∂ρ.toMeasure
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have h₁ : (∫ y, ∫ x, g x^2 * d x y ∂ρ.toMeasure ∂ν.toMeasure) ≤
      ∫ x, g x^2 * D x ∂ρ.toMeasure := by
    rw [← integral_integral_swap hw]
    refine integral_mono hw.integral_prod_left
      (masked (hg.pow_const _) (square_bound hg') hD) ?_
    intro x
    change (∫ y, g x^2 * d x y ∂ν.toMeasure) ≤ g x^2 * D x
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hd x) (sq_nonneg _)
  have h₂ : (∫ y, ∫ x, d x y ∂ρ.toMeasure ∂ν.toMeasure) ≤ ∫ x, D x ∂ρ.toMeasure := by
    rw [← integral_integral_swap hi]
    exact integral_mono hi.integral_prod_left
      (hD.integrable_of_hasCompactSupport (.of_compactSpace _)) hd
  have h₃ := (integrable_const (μ := ν.toMeasure) (64*A^2)).add
    (hw.integral_prod_right.const_mul 64)
  have h₄ := hi.integral_prod_right.const_mul (32*V)
  rw [integral_integral_swap hs]
  refine (integral_mono hs.integral_prod_right (h₃.add h₄) ?_).trans ?_
  · intro y
    exact point (hp.comp (continuous_id.prodMk continuous_const))
      (hq.comp (continuous_id.prodMk continuous_const)) (fun x => hn x y)
      (fun x => hl x y) (fun x => hh x y) hg hg' (u y) (hu' y) (hA y)
  rw [integral_add' h₃ h₄,integral_add' (integrable_const _) (hw.integral_prod_right.const_mul _)]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
  have h₅ : 0 ≤ ∫ y, ∫ x, g x^2 * d x y ∂ρ.toMeasure ∂ν.toMeasure :=
    integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₆ : 0 ≤ ∫ y, ∫ x, d x y ∂ρ.toMeasure ∂ν.toMeasure :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  change 64*A^2 + 64*(∫ y, ∫ x, g x^2 * d x y ∂ρ.toMeasure ∂ν.toMeasure) +
    32*V*(∫ y, ∫ x, d x y ∂ρ.toMeasure ∂ν.toMeasure) ≤ 256 * (A^2 + _ + V * _)
  linarith only [h₁,h₅,sq_nonneg A,mul_nonneg hv h₆,mul_le_mul_of_nonneg_left h₂ hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare
end
