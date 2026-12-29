module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import Mathlib.MeasureTheory.Integral.Pi

/-! The smeared angular word recovers the magnetic word on the raw field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical NonGaussian MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Shear.Net.Quadrature (tile integral_tile)
open Uniqueness.Rank.Radial
open Uniqueness.Rank.Radial.Angular
open scoped ComplexConjugate

variable {n : ℕ} {g : Fin n → RealTest} {S : LatticeFamily}

private theorem magnetic_integral (hS : IsRawField S) (a b : Spacing) {f : RealTest}
    (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    (∫ x : Point 2, ((b.val * f (round a x) : ℝ) : ℂ) * (XY.point (σ (tile a x)) : ℂ)) =
      magnetic (b.val • S a σ) f := by
  let F (v : Site) := ((b.val * f (Stress.position a v) : ℝ) : ℂ) * (XY.point (σ v) : ℂ)
  change (∫ x, F (tile a x)) = _
  have hm := (measurable_of_countable F).comp (measurable_translationSite a)
  have hi : Integrable (fun x => F (tile a x)) :=
    ((integrable_round a hf).norm.const_mul b.val).mono' hm.aestronglyMeasurable
      (.of_forall fun x => by
        simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg b.property.le,
          Circle.norm_coe, mul_one, round, Complex.ofReal_mul, le_refl])
  have hs : HasSum (fun v => a.val ^ 3 • F v) (magnetic (b.val • S a σ) f) := by
    refine (Collision.hasSum_magnetic hS (fun _ => b) a σ f).congr_fun fun v => ?_
    rw [Algebra.smul_def]
    change ((a.val ^ 3 : ℝ) : ℂ) * F v =
      ((a.val ^ 3 * b.val * f (Stress.position a v) : ℝ) : ℂ) * (XY.point (σ v) : ℂ)
    simp only [F, Complex.ofReal_mul, mul_assoc]
  apply Complex.ext
  · calc
      _ = ∫ x, (F (tile a x)).re := (Complex.reCLM.integral_comp_comm hi).symm
      _ = ∑' v, a.val ^ 3 * (F v).re :=
        integral_tile a (fun v => (F v).re) (Complex.reCLM.integrable_comp hi)
      _ = _ := by simpa only [map_smul, Complex.reCLM_apply, smul_eq_mul]
        using (Complex.reCLM.hasSum hs).tsum_eq
  · calc
      _ = ∫ x, (F (tile a x)).im := (Complex.imCLM.integral_comp_comm hi).symm
      _ = ∑' v, a.val ^ 3 * (F v).im :=
        integral_tile a (fun v => (F v).im) (Complex.imCLM.integrable_comp hi)
      _ = _ := by simpa only [map_smul, Complex.imCLM_apply, smul_eq_mul]
        using (Complex.imCLM.hasSum hs).tsum_eq

theorem evaluation (hS : IsRawField S) (a b : Spacing) (q : Fin n → Bool)
    (hg : ∀ j, HasCompactSupport ⇑(g j)) (σ : SpinConfiguration 2) :
    Response.observable (smear a b q g) σ = Wall.Read.Word.charge q g (b.val • S a σ) := by
  let F (j : Fin n) (x : Point 2) :=
    ((b.val * g j (round a x) : ℝ) : ℂ) *
      (if q j then (XY.point (σ (tile a x)) : ℂ) else conj (XY.point (σ (tile a x)) : ℂ))
  have hF (j : Fin n) : Integrable (F j) := by
    have hm := (measurable_of_countable
      (fun v : Site => ((b.val * g j (Stress.position a v) : ℝ) : ℂ) *
        (if q j then (XY.point (σ v) : ℂ) else conj (XY.point (σ v) : ℂ)))).comp
          (measurable_translationSite a)
    refine ((integrable_round a (hg j)).norm.const_mul b.val).mono' hm.aestronglyMeasurable
      (.of_forall fun x => ?_)
    cases hq : q j <;>
      simp [F, hq, round, Complex.norm_real, Real.norm_of_nonneg b.property.le]
  have hp : Integrable (fun y : Config 2 n => ∏ j, F j (y j)) := Integrable.fintype_prod hF
  have hletter (y : Config 2 n) :
      (∏ j, F j (y j)).re =
        (∏ j, g j (round a (y j))) * plain a b q y (XY.points Site σ) := by
    have hchar :
        ((Replica.Matching.charge q (tile a ∘ y) (XY.points Site σ) : Circle) : ℂ) =
          ∏ j, if q j then (XY.point (σ (tile a (y j))) : ℂ)
            else conj (XY.point (σ (tile a (y j))) : ℂ) := by
      change (Circle.coeHom.comp (XY.Current.evalHom (XY.points Site σ)))
        (∏ j, if q j then XY.evaluation (tile a (y j)) else (XY.evaluation (tile a (y j)))⁻¹) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases hq : q j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Circle.coe_inv_eq_conj (XY.point (σ (tile a (y j))))
      · rfl
    rw [plain, ContinuousMap.smul_apply, Lattice.test_apply, smul_eq_mul, XY.re, hchar]
    simp only [F, Finset.prod_mul_distrib,
      ← Complex.ofReal_prod, Fin.prod_const, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  change ContinuousMap.evalCLM ℝ (XY.points Site σ) (smear a b q g) = _
  rw [integral _ a b q hg]
  simp only [ContinuousMap.evalCLM_apply]
  simp_rw [← hletter]
  have hr := Complex.reCLM.integral_comp_comm hp
  change (∫ y : Config 2 n, (∏ j, F j (y j)).re) =
    (∫ y : Config 2 n, ∏ j, F j (y j)).re at hr
  rw [hr, integral_fintype_prod_volume_eq_prod, Wall.Read.Word.charge]
  apply congrArg Complex.re
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := magnetic_integral hS a b (hg j) σ
  cases hq : q j
  · simp only [F, hq, Bool.false_eq_true, ↓reduceIte]
    have he (x : Point 2) :
        ((b.val * g j (round a x) : ℝ) : ℂ) * conj (XY.point (σ (tile a x)) : ℂ) =
          conj (((b.val * g j (round a x) : ℝ) : ℂ) * (XY.point (σ (tile a x)) : ℂ)) := by
      rw [map_mul, Complex.conj_ofReal]
    simp_rw [he, integral_conj, h]
  · simpa only [F, hq, ↓reduceIte] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
