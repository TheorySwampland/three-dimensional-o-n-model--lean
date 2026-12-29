module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Chart
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Exact cell quadrature for weighted magnetic windows on each
thermal row, in the same magnetic unit as the point reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Infrared.Moving (sample word)
open Stress.Multiple.Expansion.Window (Block)
open Integral (tensor tests tensor_integral tensor_integrable)

local notation "Ω" => SpinConfiguration 2

variable {S : LatticeFamily} {a : Spacing} {n : ℕ} {W : Ω → ℝ}

private theorem weighted_expectation (b : Length.Band) (a z : Spacing) (W : Ω → ℝ)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (x : Config 2 n) :
    z.val^n * (∫ σ, W σ * tensor a l f σ x ∂(XY.freeState b).toMeasure) =
      entry b z W l (Collision.cell a ∘ x) * tests a f x := by
  have he (σ : Ω) : W σ * tensor a l f σ x =
      tests a f x * (W σ * ∏ i, (σ (Collision.cell a (x i))).val (l i)) := by
    simp only [tensor,Integral.leg,tests,Finset.prod_mul_distrib]
    ring
  simp only [he,integral_const_mul,entry,Function.comp_apply]
  ring

theorem quadrature_tensor (hS : IsRawField S) (b : Length.Band) (ha : a.val ≤ 1)
    (z : Spacing) (hw : Continuous W) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Integrable (fun x : Config 2 n => entry b z W l (Collision.cell a ∘ x) * tests a f x) ∧
      (∫ σ, W σ * (∏ i, (z.val • S a σ) (componentTest (l i) (f i)))
        ∂(XY.freeState b).toMeasure) =
        ∫ x : Config 2 n, entry b z W l (Collision.cell a ∘ x) * tests a f x := by
  let ν := (XY.freeState b).toMeasure
  let F : C(Ω,ℝ) := ⟨W,hw⟩
  have hi : Integrable (fun p : Ω × Config 2 n => W p.1 * tensor a l f p.1 p.2)
      (ν.prod volume) :=
    (tensor_integrable (XY.freeState b) ha l f).bdd_mul
      (hw.measurable.comp measurable_fst).aestronglyMeasurable (c := ‖F‖)
      (ae_of_all _ fun p => ContinuousMap.norm_coe_le_norm F p.1)
  refine ⟨(hi.integral_prod_right.const_mul (z.val^n)).congr
    (ae_of_all _ (weighted_expectation b a z W l f)),?_⟩
  calc
    _ = z.val^n * ∫ σ, ∫ x, W σ * tensor a l f σ x ∂volume ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      change W σ * (∏ i, (z.val • S a σ) (componentTest (l i) (f i))) =
        z.val^n * ∫ x, W σ * tensor a l f σ x
      rw [tensor_integral hS ha z l f σ,integral_const_mul]
      ring
    _ = z.val^n * ∫ x, ∫ σ, W σ * tensor a l f σ x ∂ν :=
      congrArg (z.val^n * ·) (integral_integral_swap hi)
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (weighted_expectation b a z W l f))

theorem quadrature (hS : IsRawField S) (b : Length.Band) (ha : a.val ≤ 1)
    (z : Spacing) (hw : Continuous W) (A : Block) :
    Integrable (fun x : Config 2 A.n => entry b z W A.l (Collision.cell a ∘ x) * tests a A.f x) ∧
      (∫ σ, W σ * sample hS a z (word A) σ ∂(XY.freeState b).toMeasure) =
        (Real.sqrt 2)^A.n * ∫ x : Config 2 A.n, entry b z W A.l (Collision.cell a ∘ x) * tests a A.f x := by
  obtain ⟨hi,he⟩ := quadrature_tensor hS b ha z hw A.l A.f
  have hsample (σ : Ω) : sample hS a z (word A) σ =
      (Real.sqrt 2)^A.n * ∏ i, (z.val • S a σ) (componentTest (A.l i) (A.f i)) := by
    change (∏ i, (Real.sqrt 2 • (z.val • S a σ)) (componentTest (A.l i) (A.f i))) = _
    simp only [smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hi,?_⟩
  rw [← he,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change W σ * sample hS a z (word A) σ = _
  rw [hsample]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
