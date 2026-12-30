module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
import Mathlib.MeasureTheory.Integral.Pi

/-! Cell quadrature for magnetic words with different displacements and
a bounded observable between the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory Filter QFTInfra.Foundation
open Collision (cell rounded integrable_rounded)
open Thermal.Reheat.Integral (leg measurable_leg leg_le leg_integral)
open Planar.Stress.Fixed (Observable IsBoundedObservable)

variable {S : LatticeFamily} {a : Spacing} {n : ℕ}

def sites (a : Spacing) (d : Fin n → Site → Site) (x : Config 2 n) : Fin n → Site :=
  fun i => d i (cell a (x i))

def weightedMoment (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : ℝ)
    (l : Fin n → Fin 2) (p : Fin n → Site) (Z : Observable) : ℝ :=
  z ^ n * ∫ σ, (∏ i, (σ (p i)).val (l i)) * Z σ ∂ν.toMeasure

private def spread (a : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (d : Fin n → Site → Site) (Z : Observable) (σ : SpinConfiguration 2) (x : Config 2 n) : ℝ :=
  (∏ i, leg a (l i) (f i) (σ ∘ d i) (x i)) * Z σ

private theorem spread_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (ha : a.val ≤ 1)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (d : Fin n → Site → Site)
    {Z : Observable} (hZ : IsBoundedObservable Z) :
    Integrable (Function.uncurry (spread a l f d Z)) (ν.toMeasure.prod volume) := by
  let g (i : Fin n) (x : Point 2) := |f i (rounded a x)|
  have hi : Integrable (fun x : Config 2 n => ∏ i, g i (x i)) :=
    Integrable.fintype_prod (f := g) (μ := fun _ => volume)
      (fun i => (integrable_rounded (f i) ha).abs)
  have hm (i : Fin n) : Measurable (fun p : SpinConfiguration 2 × Config 2 n =>
      leg a (l i) (f i) (p.1 ∘ d i) (p.2 i)) := by
    have ht : Continuous (fun p : SpinConfiguration 2 × Config 2 n => p.1 ∘ d i) :=
      continuous_pi fun j => (continuous_apply (d i j)).comp continuous_fst
    have hv : Measurable (fun p : SpinConfiguration 2 × Config 2 n => (p.1 ∘ d i, p.2 i)) :=
      ht.measurable.prodMk ((measurable_pi_apply i).comp measurable_snd)
    simpa only [Function.comp_def, Function.uncurry] using! (measurable_leg a (l i) (f i)).comp hv
  have hs : Measurable (Function.uncurry (spread a l f d Z)) :=
    (Finset.measurable_fun_prod Finset.univ fun i _ => hm i).mul (hZ.1.comp measurable_fst)
  obtain ⟨C, hC⟩ := hZ.2
  refine ((hi.comp_snd ν.toMeasure).mul_const C).mono' hs.aestronglyMeasurable (.of_forall fun p => ?_)
  simp only [Function.uncurry, spread, norm_mul, norm_prod]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => leg_le a (l i) (f i) _ _)) ((Real.norm_eq_abs _).trans_le (hC _))
    (norm_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem quadrature (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S) (ha : a.val ≤ 1)
    (z : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest) (d : Fin n → Site → Site)
    {Z : Observable} (hZ : IsBoundedObservable Z) :
    let D := fun x => Thermal.Reheat.Integral.tests a f x * weightedMoment ν z.val l (sites a d x) Z
    Integrable D ∧
      (∫ σ, (∏ i, (z.val • S a (σ ∘ d i)) (componentTest (l i) (f i))) * Z σ ∂ν.toMeasure) = ∫ x, D x := by
  have hi := spread_integrable ν ha l f d hZ
  have he (x : Config 2 n) :
      z.val ^ n * (∫ σ, spread a l f d Z σ x ∂ν.toMeasure) =
        Thermal.Reheat.Integral.tests a f x * weightedMoment ν z.val l (sites a d x) Z := by
    simp only [spread, leg, Finset.prod_mul_distrib, Thermal.Reheat.Integral.tests, weightedMoment,
      sites, Function.comp_apply, mul_assoc, integral_const_mul]
    rw [mul_left_comm]
  have h (σ : SpinConfiguration 2) :
      (∏ i, (z.val • S a (σ ∘ d i)) (componentTest (l i) (f i))) * Z σ =
        z.val ^ n * ∫ x, spread a l f d Z σ x := by
    simp only [smul_apply, smul_eq_mul, leg_integral hS ha, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, spread, integral_mul_const, mul_assoc]
    exact congrArg (fun c : ℝ => z.val ^ n * (c * Z σ))
      (integral_fintype_prod_eq_prod (μ := fun _ => volume) (fun i => leg a (l i) (f i) (σ ∘ d i))).symm
  refine ⟨(hi.integral_prod_right.const_mul _).congr (.of_forall he), ?_⟩
  simp only [h, integral_const_mul]
  rw [integral_integral_swap hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
