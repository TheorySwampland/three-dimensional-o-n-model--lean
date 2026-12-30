module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Positive
import ONModel3D.StatisticalMechanics.FiniteVolume

/-! The finite-volume laws have the same null sets at any two
temperatures. Hence every digit pattern used in the critical
conditional product is available also on each thermal row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection

open MeasureTheory StatisticalMechanics
open Critical (Spacing)
open Equator.Plane (Bit data measurable_word)
open Equator.Loop.Time.Light (Index)
open Equator.Loop.Time.Light.Wave (rest)

private theorem volume_ac (b c : ℝ) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    (volumeLaw b Λ 0 σ).toMeasure ≪ (volumeLaw c Λ 0 σ).toMeasure := by
  have hac : (patternLaw (N := 2) b Λ 0).toMeasure ≪ (patternLaw c Λ 0).toMeasure := by
    let Z := ∫ η, weight (N := 2) c Λ 0 η ∂reference 2 Λ
    have hZ : 0 < Z := partition_pos c Λ 0
    have hm := ((continuous_weight (N := 2) c Λ 0).div_const Z).measurable
    exact (withDensity_absolutelyContinuous ..).trans (withDensity_absolutelyContinuous'
      hm.ennreal_ofReal.aemeasurable (.of_forall fun _ =>
        (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ)).ne'))
  simp only [volumeLaw,ProbabilityMeasure.toMeasure_map]
  exact hac.map (continuous_fill Λ σ).measurable

variable (β : ℕ → Length.Band)

theorem mass_pos (p : Index) (w : Law.Words p) : 0 < Law.mass β p w := by
  have h : (data (Equator.Plane.sample p.2.1)).toMeasure ≪
      (data (sample (β p.1) p.2.1)).toMeasure := by
    simp only [data,ProbabilityMeasure.toMeasure_map]
    exact (volume_ac _ _ _ _).map measurable_word
  have h₀ := Planar.Recovery.Plane.Arm.Intersection.mass_pos p w
  change 0 < (data (Equator.Plane.sample p.2.1)).toMeasure.real
    (UniqueCFT.Entropy.cylinder w) at h₀
  change 0 < (data (sample (β p.1) p.2.1)).toMeasure.real (UniqueCFT.Entropy.cylinder w)
  rw [measureReal_def] at h₀ ⊢
  refine ENNReal.toReal_pos (fun hz => ?_) (measure_ne_top _ _)
  rw [h hz,ENNReal.toReal_zero] at h₀
  exact lt_irrefl _ h₀

theorem weight_rest_pos (p : Index) (s : Finset Bit) (w : Law.Words p) :
    0 < UniqueCFT.Entropy.weight (data (sample (β p.1) p.2.1)) (rest s w) :=
  (mass_pos β p w).trans_le (Planar.Recovery.Plane.Hole.Entropy.weight_restrict_le _ _ w)

theorem reference_pos (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index) (w : Law.Words p) :
    0 < Law.reference β a X Y p w :=
  div_pos (mul_pos (weight_rest_pos β p _ w) (weight_rest_pos β p _ w)) (weight_rest_pos β p _ w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection
