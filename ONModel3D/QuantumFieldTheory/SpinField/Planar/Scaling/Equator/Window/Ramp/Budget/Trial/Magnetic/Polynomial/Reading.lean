module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Fresh
import Mathlib.Tactic.Ring

/-! # The signed channel before clipping and its centered moment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

def leg (j : Tag) (i : Fin 2) (σ : Channel.Field) : ℝ :=
  Relay.reading j.2.1 j.2.2 σ i

theorem continuous_leg (j : Tag) (i : Fin 2) : Continuous (leg j i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (Relay.continuous_reading _ _)

def raw (j : Tag) (σ : Channel.Field) (z : Relay.Bit) : ℝ :=
  affine 1 (leg j 0 σ) (leg j 1 σ) z

theorem raw_eq (j : Tag) (σ : Channel.Field) (z : Relay.Bit) :
    raw j σ z = Relay.law (fun i => leg j i σ) z := by
  rw [Relay.law,Fin.sum_univ_two]
  rfl

def product (A : Finset Tag) (y : Draw) (σ : Channel.Field) : ℝ :=
  ∏ j ∈ A, raw j σ (y j)

theorem continuous_product (A : Finset Tag) (y : Draw) : Continuous (product A y) := by
  refine continuous_finsetProd A fun j _ => ?_
  exact continuous_const.add ((continuous_const.mul (continuous_leg j 0)).add
    (continuous_const.mul (continuous_leg j 1)))

theorem measurable_product (A : Finset Tag) : Measurable (Function.uncurry (product A)) := by
  refine Finset.measurable_fun_prod A fun j _ => ?_
  have hm (i : Fin 2) : Measurable fun p : Draw × Channel.Field => Relay.answer (p.1 j) i :=
    (measurable_of_finite (fun y => Relay.answer y i)).comp
      ((measurable_pi_apply j).comp measurable_fst)
  exact measurable_const.add (((hm 0).mul ((continuous_leg j 0).measurable.comp measurable_snd)).add
    ((hm 1).mul ((continuous_leg j 1).measurable.comp measurable_snd)))

theorem product_update {A : Finset Tag} {j : Tag} (hj : j ∉ A) (y : Draw)
    (z : Relay.Bit) (σ : Channel.Field) :
    product (insert j A) (Function.update y j z) σ = raw j σ z * product A y σ := by
  rw [product,prod_insert hj,Function.update_self,product]
  exact congrArg (_ * ·) (prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (show k ≠ j from fun h => hj (h ▸ hk))])

def polynomial (μ : Channel.State) (A : Finset Tag) (f : Channel.Field → ℝ)
    (a : ℝ) (y : Draw) : ℝ :=
  (∫ σ, f σ * product A y σ ∂μ.toMeasure) - a

theorem measurable_polynomial (μ : Channel.State) (A : Finset Tag)
    {f : Channel.Field → ℝ} (hf : Continuous f) (a : ℝ) : Measurable (polynomial μ A f a) :=
  (((hf.measurable.comp measurable_snd).mul
    (measurable_product A)).stronglyMeasurable.integral_prod_right'.measurable).sub measurable_const

theorem polynomial_update (μ : Channel.State) {A : Finset Tag} {j : Tag} (hj : j ∉ A)
    {f : Channel.Field → ℝ} (hf : Continuous f) (a : ℝ) (y : Draw) (z : Relay.Bit) :
    polynomial μ (insert j A) f a (Function.update y j z) =
      affine (polynomial μ A f a y)
        (polynomial μ A (fun σ => f σ * leg j 0 σ) 0 y)
        (polynomial μ A (fun σ => f σ * leg j 1 σ) 0 y) z := by
  let g := fun σ => f σ * product A y σ
  let t := fun i σ => f σ * leg j i σ * product A y σ
  have hg : Integrable g μ.toMeasure :=
    (hf.mul (continuous_product A y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht (i : Fin 2) : Integrable (fun σ => Relay.answer z i * t i σ) μ.toMeasure :=
    (((hf.mul (continuous_leg j i)).mul (continuous_product A y)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have he (σ : Channel.Field) :
      f σ * product (insert j A) (Function.update y j z) σ =
        g σ + (Relay.answer z 0 * t 0 σ + Relay.answer z 1 * t 1 σ) := by
    simp only [product_update hj,g,t,raw,affine]
    ring
  simp only [polynomial,he,sub_zero,affine]
  have hm : Integrable (fun σ => Relay.answer z 0 * t 0 σ + Relay.answer z 1 * t 1 σ)
      μ.toMeasure := (ht 0).add (ht 1)
  rw [integral_add hg hm,integral_add (ht 0) (ht 1),
    integral_const_mul,integral_const_mul]
  unfold g t
  ring

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
