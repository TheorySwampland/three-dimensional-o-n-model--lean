module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability in the report, signal and velocity parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

variable {U : Type*} [MeasurableSpace U]

theorem measurable_posterior_with (ν : ProbabilityMeasure Ω)
    {S : U → I → Ω → ℝ} {y : U → I → ℝ} {X : U → Ω → ℝ}
    (hS : ∀ i, Measurable fun p : U × Ω => S p.1 i p.2)
    (hy : ∀ i, Measurable fun u => y u i)
    (hX : Measurable fun p : U × Ω => X p.1 p.2) :
    Measurable fun u => posterior ν (S u) (y u) (X u) := by
  have hl : Measurable fun p : U × Ω => likelihood (S p.1) (y p.1) p.2 := by
    unfold likelihood
    exact ((Finset.measurable_fun_sum _ (fun i _ =>
      (((hy i).comp measurable_fst).sub (hS i)).pow_const 2)).neg.div_const _).exp
  exact ((hX.mul hl).stronglyMeasurable.integral_prod_right'
    (ν := ν.toMeasure)).measurable.div
      (hl.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable

variable {S : U → I × Fin 2 → Ω → ℝ}
    {V : U → I → Axis → Fin 2 → Ω → ℝ} {y : U → I × Fin 2 → ℝ}

omit [Fintype I] in
theorem measurable_score_with
    (hS : ∀ i, Measurable fun p : U × Ω => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × Ω => V p.1 i b j p.2)
    (hy : ∀ i, Measurable fun u => y u i) (i : I) (b : Axis) :
    Measurable fun p : U × Ω => score (S p.1) (V p.1) (y p.1) i b p.2 :=
  Finset.measurable_fun_sum _ fun j _ =>
    (((hy (i,j)).comp measurable_fst).sub (hS (i,j))).mul (hV i b j)

theorem measurable_mixed_with (ν : ProbabilityMeasure Ω)
    (hS : ∀ i, Measurable fun p : U × Ω => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × Ω => V p.1 i b j p.2)
    (hy : ∀ i, Measurable fun u => y u i) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      Measurable fun u => mixed ν (S u) (V u) (y u) n i b := by
  let q (i : I) (b : Axis) (u : U) := score (S u) (V u) (y u) i b
  have hq (i : I) (b : Axis) : Measurable fun p : U × Ω => q i b p.1 p.2 :=
    measurable_score_with hS hV hy i b
  have h₁ (i : I) (b : Axis) := measurable_posterior_with ν (X := q i b) hS hy (hq i b)
  have h₂ (i j : I) (a b : Axis) := measurable_posterior_with ν
    (X := fun u => q i a u * q j b u) hS hy ((hq i a).mul (hq j b))
  have h₃ (i j k : I) (a b c : Axis) := measurable_posterior_with ν
    (X := fun u => q i a u * q j b u * q k c u) hS hy (((hq i a).mul (hq j b)).mul (hq k c))
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · exact measurable_const
  · exact measurable_const
  · exact (h₂ (i 0) (i 1) (b 0) (b 1)).sub
      ((h₁ (i 0) (b 0)).mul (h₁ (i 1) (b 1)))
  · have hx := h₁ (i 0) (b 0)
    have hy' := h₁ (i 1) (b 1)
    have hz := h₁ (i 2) (b 2)
    exact ((((h₃ (i 0) (i 1) (i 2) (b 0) (b 1) (b 2)).sub
      ((h₂ (i 0) (i 1) (b 0) (b 1)).mul hz)).sub
      ((h₂ (i 0) (i 2) (b 0) (b 2)).mul hy')).sub
      ((h₂ (i 1) (i 2) (b 1) (b 2)).mul hx)).add
      (((measurable_const.mul hx).mul hy').mul hz)
  · exact measurable_const

theorem measurable_mixed (ν : ProbabilityMeasure Ω)
    {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    (hS : ∀ i, Measurable (S i)) (hV : ∀ i b j, Measurable (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Measurable fun y => mixed ν S V y n i b :=
  measurable_mixed_with ν (S := fun _ => S) (V := fun _ => V)
    (y := id) (fun k => (hS k).comp measurable_snd)
    (fun k a j => (hV k a j).comp measurable_snd) measurable_pi_apply n i b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
