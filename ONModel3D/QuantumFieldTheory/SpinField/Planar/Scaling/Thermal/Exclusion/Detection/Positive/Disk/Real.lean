module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Buffer

/-! The real four-entropy difference is nonnegative and
monotone with the size of the observed exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open InformationTheory

variable {n : ℕ} (hn : h ≤ n)

theorem cost_real : (cost S n).toReal = conditionalCost S hn := by
  let μ := vacuum.map (coord n)
  let ν := (redrawn S).map (coord n)
  let f := ratio S hn
  have hm := (coord n).continuous.measurable
  have : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have hp : ∀ x, 0 < f x := ratio_pos _ _
  have he : μ = ν.withDensity (fun x => ENNReal.ofReal (f x)) := relative hp (ratio_test S hn)
  have ha : μ ≪ ν := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hl : llr μ ν =ᵐ[μ] fun x => Real.log (f x) := by
    have hr : μ.rnDeriv ν =ᵐ[ν] fun x => ENNReal.ofReal (f x) := by
      rw [he]
      exact Measure.rnDeriv_withDensity ν f.continuous.measurable.ennreal_ofReal
    filter_upwards [ha.ae_le hr] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (hp x).le]
  change (klDiv μ ν).toReal = _
  rw [toReal_klDiv_of_measure_eq ha (by simp),integral_congr_ae hl]
  unfold μ
  rw [integral_map hm.aemeasurable (f.continuous.log
    (fun x => (hp x).ne')).aestronglyMeasurable]
  exact ratio_mean S hn

theorem cost_nonneg : 0 ≤ conditionalCost S hn :=
  (cost_real S hn) ▸ ENNReal.toReal_nonneg

theorem cost_increase {m : ℕ} (hm : h ≤ m) (hle : m ≤ n) :
    conditionalCost S hm ≤ conditionalCost S hn := by
  rw [← cost_real,← cost_real]
  exact ENNReal.toReal_mono (by rw [cost_eq S hn]; exact ENNReal.ofReal_ne_top) (cost_mono S hle)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
