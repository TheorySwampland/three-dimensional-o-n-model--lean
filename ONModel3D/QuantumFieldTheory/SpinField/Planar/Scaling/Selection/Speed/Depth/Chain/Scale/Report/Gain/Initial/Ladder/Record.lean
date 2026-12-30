module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Posterior
import Mathlib.Tactic.Linarith

/-! The law of the words of a report as a measure, and two samples which
are compared pair by pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {c : Site} {L n : ℕ}

theorem exists_record (P : Sensor A c L) (ν : ProbabilityMeasure Ω) (n : ℕ) :
    ∃ ρ : Measure (Word A n), IsProbabilityMeasure ρ ∧ P.Records ν ρ := by
  have htotal : ∑ y : Word A n, P.mass ν y = 1 := by
    unfold Recovery.Letter.Sensor.mass
    rw [← integral_finsetSum _ fun y _ => (P.weight_test y).integrable _]
    have (σ : Ω) : ∑ y : Word A n, P.weight y σ = 1 := (P.array n σ).total
    simp only [this,integral_const,probReal_univ,one_smul]
  refine ⟨finiteLaw (P.mass ν),finiteLaw_probability (fun y => (P.mass_pos ν y).le) htotal,
    fun y => ?_⟩
  have he : finiteLaw (P.mass ν) {y} = ENNReal.ofReal (P.mass ν y) := by
    simp [finiteLaw,Set.indicator]
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (P.mass_pos ν y).le)

theorem record_integral {P : Sensor A c L} {ν : ProbabilityMeasure Ω} {ρ : Measure (Word A n)}
    [IsProbabilityMeasure ρ] (hr : P.Records ν ρ) {Z : Word A n × Ω → ℝ} {B : ℝ} (hZ : Test Z B) :
    (∫ p, Z p ∂ρ ⊗ₘ P.posterior ν n) =
      ∑ y, ∫ σ, P.weight y σ * Z (y,σ) ∂ν.toMeasure := by
  rw [Measure.integral_compProd (hZ.integrable _),integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hr y,smul_eq_mul]
  exact P.posterior_mean ν y _

/-- If two independent samples satisfy a bound pair by pair, so do the means. -/
theorem pair_mean {E : Type} [MeasurableSpace E] {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {F Z : E → ℝ} {A B : ℝ} (hF : Test F A) (hZ : Test Z B)
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂Q, |F x - F y| ≤ Z x + Z y) :
    |(∫ x, F x ∂P) - ∫ y, F y ∂Q| ≤ (∫ x, Z x ∂P) + ∫ y, Z y ∂Q := by
  have h₁ : ∀ᵐ x ∂P, |F x - ∫ y, F y ∂Q| ≤ Z x + ∫ y, Z y ∂Q := by
    filter_upwards [h] with x hx
    have he : F x - (∫ y, F y ∂Q) = ∫ y, (F x - F y) ∂Q := by
      rw [integral_sub (integrable_const _) (hF.integrable Q),integral_const,probReal_univ,one_smul]
    have hs : (∫ y, (Z x + Z y) ∂Q) = Z x + ∫ y, Z y ∂Q := by
      rw [integral_add (integrable_const _) (hZ.integrable Q),integral_const,probReal_univ,one_smul]
    rw [he,← hs]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae
      ((integrable_const _).sub (hF.integrable Q)).abs
      ((integrable_const _).add (hZ.integrable Q)) hx)
  have he : (∫ x, F x ∂P) - (∫ y, F y ∂Q) = ∫ x, (F x - ∫ y, F y ∂Q) ∂P := by
    rw [integral_sub (hF.integrable P) (integrable_const _),integral_const,probReal_univ,one_smul]
  have hs : (∫ x, (Z x + ∫ y, Z y ∂Q) ∂P) = (∫ x, Z x ∂P) + ∫ y, Z y ∂Q := by
    rw [integral_add (hZ.integrable P) (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [he,← hs]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae
    ((hF.integrable P).sub (integrable_const _)).abs
    ((hZ.integrable P).add (integrable_const _)) h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
