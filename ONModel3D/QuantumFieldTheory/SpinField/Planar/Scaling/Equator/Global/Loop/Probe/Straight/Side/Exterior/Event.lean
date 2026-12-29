module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Local.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Local.Fixed
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
public import UniqueCFT.Entropy.StateDeficit

/-! Condition a fixed digit event by resampling its sites. The resulting test is continuous and local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set StatisticalMechanics PhaseDiagram
open scoped Topology
open UniqueCFT.Entropy
open UniqueCFT.Entropy renaming weight → bitMass
open Plane (Bit data)
open Plane.Bridge (Row Config hit area agree measurable_hit row_weight entry)
open NonGaussian (betaChi)

namespace Exterior

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit} {D : Finset Site} {β : ℝ}

theorem restricted (hg : IsGibbsState β ν) (z : Row t) (hd : Disjoint (area t) D)
    {f : Config → ℝ} (hm : Measurable f) (hi : Integrable f ν.toMeasure) :
    (∫ τ in hit z, f τ ∂ν.toMeasure) =
      ∫ σ in hit z, ∫ τ, f τ ∂(updateLaw β D σ).toMeasure ∂ν.toMeasure := by
  rw [← integral_indicator (measurable_hit z), ← integral_indicator (measurable_hit z),
    integral_update_of_gibbs hg D (hi.indicator (measurable_hit z))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he (η : Pattern 2 D) : fillRegion D σ η ∈ hit z ↔ σ ∈ hit z := by
    apply agree
    intro i hi
    simp only [fillRegion, dite_eq_right (Finset.disjoint_left.mp hd hi)]
  simp only [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (continuous_fill D σ).measurable.aemeasurable
    (hm.indicator (measurable_hit z)).aestronglyMeasurable]
  by_cases hσ : σ ∈ hit z
  · simp only [Set.indicator, he, hσ, ↓reduceIte]
    rw [integral_map (continuous_fill D σ).measurable.aemeasurable hm.aestronglyMeasurable]
  · simp [Set.indicator, he, hσ]

theorem local_event (hg : IsGibbsState β ν) (x : Row s) :
    ∃ F : C(Pattern 2 (neighborhood (area s)), ℝ),
      (∫ σ, observe F σ ∂ν.toMeasure) = bitMass (data ν) x ∧
      ∀ {t : Finset Bit}, Disjoint (area t) (area s) → ∀ z : Row t,
        (∫ σ in hit z, observe F σ ∂ν.toMeasure) = jointWeight (data ν) x z := by
  have hx : MeasurableSet[CenterPlane.observed 2 (area s : Set Site)] (hit x) :=
    ⟨measurable_hit x, fun _ _ h => agree h x⟩
  let Y : C(Config, ℝ) := ⟨_, Plane.Bridge.continuous_update_event hx
    (continuous_const (y := (1:ℝ))) β⟩
  have hl : DependsOn Y (neighborhood (area s) : Set Site) := by
    intro σ τ he
    have hh : ∀ i ∈ neighborhood (area s), σ i = τ i := he
    have hp (ω : Config) : Y ω =
        ∫ η in (fillRegion (area s) XY.aligned) ⁻¹' hit x,
          (1 : ℝ) * conditionalDensity β (area s) ω η ∂reference 2 (area s) :=
      Plane.Bridge.on_pattern hx continuous_const β ω
    simp only [hp, conditionalDensity, weight_eq_of_neighborhood hh]
  obtain ⟨F,hF⟩ := Stiffness.Decouple.exists_observe hl
  refine ⟨F, ?_, fun {_} hd z => ?_⟩
  · rw [hF, UniqueCFT.Entropy.weight, row_weight]
    have hh := integral_update_of_gibbs hg (area s)
      ((integrable_const (1:ℝ)).indicator (measurable_hit x))
    simp only [integral_indicator (measurable_hit x), setIntegral_const, smul_eq_mul,
      mul_one] at hh
    change (∫ σ, ∫ _ in hit x, (1:ℝ) ∂(updateLaw β (area s) σ).toMeasure ∂ν.toMeasure) = _
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hh.symm
  rw [hF, jointWeight, entry]
  have hh := restricted hg z hd (measurable_const.indicator (measurable_hit x))
    ((integrable_const (1:ℝ)).indicator (measurable_hit x))
  rw [setIntegral_indicator (measurable_hit x), Set.inter_comm, setIntegral_const,
    smul_eq_mul, mul_one] at hh
  simp only [integral_indicator (measurable_hit x)] at hh
  exact hh.symm

end Exterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
