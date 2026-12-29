module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Law

/-! # The free cube as a weight on independent spins

Only the bonds with both ends in the cube enter. The marginal law of
the free cube has this weight on every set inside the cube, including
sets that touch its wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open InformationTheory StatisticalMechanics PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
open Plane (sample)

variable {n : ℕ} {S : Finset Site}

def total (n : ℕ) : ℝ := ∫ η, weight betaChi (box n) 0 η ∂reference 2 (box n)

theorem total_pos (n : ℕ) : 0 < total n := partition_pos betaChi (box n) 0

/-- Normalized Boltzmann weight of the free cube. -/
def cube (n : ℕ) : Weight where
  f σ := weight betaChi (box n) 0 (read (box n) σ) / total n
  continuous := ((continuous_weight (N := 2) betaChi (box n) 0).comp (continuous_read _)).div_const _
  pos _ := div_pos (Real.exp_pos _) (total_pos n)
  one := by
    have h := integral_map (μ := haar) (continuous_read (N := 2) (box n)).measurable.aemeasurable
      (f := weight betaChi (box n) 0) (continuous_weight betaChi (box n) 0).aestronglyMeasurable
    rw [reference_eq] at h
    rw [integral_div,← h]
    exact div_self (total_pos n).ne'

theorem cube_fits (h : S ⊆ box n) : (cube n).Fits (sample n) S := by
  intro E hE
  have hf := (continuous_fill (N := 2) (box n) XY.aligned).measurable
  have hs := (continuous_read (N := 2) S).measurable
  have hb := (continuous_read (N := 2) (box n)).measurable
  have hm := hf (hs hE)
  have hw := (continuous_weight (N := 2) betaChi (box n) 0).div_const (total n)
  have hq (η : Pattern 2 (box n)) : 0 < weight betaChi (box n) 0 η / total n :=
    div_pos (Real.exp_pos _) (total_pos n)
  have hp : read (N := 2) (box n) ⁻¹' (fillRegion (box n) XY.aligned ⁻¹' (read S ⁻¹' E)) =
      read S ⁻¹' E := by
    ext σ
    have he : read S (fillRegion (box n) XY.aligned (read (box n) σ)) = read S σ := by
      funext i
      exact dite_eq_left (h i.property)
    change read S (fillRegion (box n) XY.aligned (read (box n) σ)) ∈ E ↔ _
    rw [he]
    rfl
  rw [sample,XY.freeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply hf (hs hE)]
  change ((reference 2 (box n)).withDensity (fun η =>
    ENNReal.ofReal (weight betaChi (box n) 0 η / total n)) _).toReal = _
  rw [withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal
    ((hw.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn)
    (.of_forall fun η => (hq η).le),ENNReal.toReal_ofReal (integral_nonneg fun η => (hq η).le),
    ← reference_eq,setIntegral_map hm hw.aestronglyMeasurable hb.aemeasurable,hp]
  rfl

theorem cube_integral (h : S ⊆ box n) {F : Config → ℝ} (hf : Continuous F)
    (hd : DependsOn F (S : Set Site)) : (∫ σ, F σ ∂(sample n).toMeasure) = (cube n).expect F :=
  (cube_fits h).integral hf hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
