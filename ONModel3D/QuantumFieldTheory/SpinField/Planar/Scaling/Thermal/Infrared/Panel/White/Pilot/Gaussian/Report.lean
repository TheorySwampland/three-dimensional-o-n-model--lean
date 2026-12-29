module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Definition

/-! A bounded score of all recovered answers is a single query of the
actual common report. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics Equator.Window
open Energy.Answer (Bit)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord noisy measurable_noisy)
open Screen (output)

local notation "Ω" => SpinConfiguration 2

theorem score_report {ι : Type} [Fintype ι] [DecidableEq ι]
    (ν : ProbabilityMeasure Ω) {X : ℝ} {W : Ramp.Panel}
    {x : Ω → ι → Fin 2 → ℝ} {v : Report.Gaussian.Table (Coord W) → ι → Fin 2 → ℝ}
    {f : Ω → ℝ} {q : (ι → Bit) → ℝ} {e : ι → Fin 2 → ℝ}
    (hx : ∀ i j, Test (fun σ => x σ i j) 1)
    (hv : ∀ i j, Test (fun z => v z i j) 1)
    (hf : Test f 1) (hq : ∀ a, |q a| ≤ 1)
    (he : ∀ i j, (∫ p, |x p.1 i j - v (noisy X W p) i j|
      ∂ν.toMeasure.prod (Report.Gaussian.law (Coord W))) ≤ e i j) :
    |(∫ σ, f σ * score (x σ) q ∂ν.toMeasure) -
      ∫ σ, f σ * output X W (fun z => score (v z) q) σ ∂ν.toMeasure| ≤
      (∑ i, ∑ j, e i j) / 2 := by
  let ρ := Report.Gaussian.law (Coord W)
  let μ := ν.toMeasure.prod ρ
  let b := fun z => score (v z) q
  have hb : Test b 1 := score_test hv hq
  have hp : MeasurePreserving Prod.fst μ ν.toMeasure := measurePreserving_fst
  have h₁ : (∫ p, f p.1 * score (x p.1) q ∂μ) =
      ∫ σ, f σ * score (x σ) q ∂ν.toMeasure := by
    have hmap := integral_map (μ := μ) hp.measurable.aemeasurable
      (hf.mul (score_test hx hq)).1.aestronglyMeasurable
    rw [hp.map_eq] at hmap
    exact hmap.symm
  have h₂ : (∫ p, f p.1 * score (v (noisy X W p)) q ∂μ) =
      ∫ σ, f σ * output X W b σ ∂ν.toMeasure := by
    have hi : Integrable (fun p : Ω × Report.Gaussian.Table (Coord W) => f p.1 * b (noisy X W p))
        (ν.toMeasure.prod ρ) :=
      ((hf.comp measurable_fst).mul (hb.comp (measurable_noisy X W))).integrable μ
    change (∫ p, f p.1 * b (noisy X W p) ∂ν.toMeasure.prod ρ) = _
    rw [integral_prod _ hi]
    simp only [output, Report.Gaussian.smooth, integral_const_mul, noisy, b, ρ]
  have h := score_integral_error μ (fun i j => (hx i j).comp measurable_fst)
    (fun i j => (hv i j).comp (measurable_noisy X W)) (hf.comp measurable_fst) hq
  change |(∫ p, f p.1 * score (x p.1) q ∂μ) -
    ∫ p, f p.1 * score (v (noisy X W p)) q ∂μ| ≤
      (∑ i, ∑ j, ∫ p, |x p.1 i j - v (noisy X W p) i j| ∂μ) / 2 at h
  rw [h₁,h₂] at h
  exact h.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => he i j))) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
