module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Complete

/-! After cutting both rims the crossing annulus has exactly the free
finite-volume law. The identity includes arbitrary bounded Borel
tests of the annulus and keeps the partition quotient explicit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Thermal.Ring (radius)

variable {B K n : ℕ} {p : Wall.Pair} {Λ : Finset Site}
    {f : SpinConfiguration 2 → ℝ}

theorem free_eq (hf : Measurable f) (hs : DependsOn f (Λ : Set Site)) :
    (∫ σ, f σ ∂(Door.law Λ).toMeasure) =
      ∫ σ, f σ ∂(XY.freeLaw betaChi Λ).toMeasure := by
  rw [Door.law,XY.freeLaw,volumeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,integral_map (continuous_fill _ _).measurable.aemeasurable
      hf.aestronglyMeasurable,integral_map (continuous_fill _ _).measurable.aemeasurable
        hf.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun η => hs fun x hx => ?_)
  simp only [fillRegion,dite_eq_left (show x ∈ Λ from hx)]

theorem joint (hg : Wall.Geometry p B K n) (hf : IsBoundedObservable f)
    (hs : DependsOn f (annulus B K n : Set Site)) :
    (∫ σ, Door.factor (XY.freeState betaChi) (first B K n) σ *
      Door.factor (XY.freeState betaChi) (second B n) σ * f σ ∂Wall.vacuum) =
      quotient B K n *
        ∫ σ, f σ ∂(region (cutBox B K n) K (radius B K n) betaChi_pos.le).toMeasure := by
  have hloc := hs.mono (Finset.coe_subset.mpr (annulus_subset hg))
  have he := Reverse.integral_cut_borel free_at_chi hf hloc
    (H := fun _ => 1) (.of_continuous continuous_const) (fun _ _ => rfl)
  simp only [mul_one,Door.integral_factor] at he
  rw [region_critical ((band_annulus hg).trans (annulus_subset hg)), ← free_eq hf.1 hloc, ← he,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by
    dsimp only
    rw [factor_eq hg,mul_assoc,mul_comm _ (f σ)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
