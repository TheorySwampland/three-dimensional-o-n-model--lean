module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Factor
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
public import ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # A three-layer formula for the likelihood of each exterior record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

open PhaseDiagram.Pressure LayerBridge.Surface

theorem sample_updates (s : Finset Bit) :
    ∀ᶠ n in atTop, Updates betaChi (area s) (sample n) := by
  filter_upwards [eventually_subset_box (neighborhood (area s))] with n hn
  exact updates_iff.mpr (integral_resample_of_interior betaChi hn 0 XY.aligned)

theorem rotated (h : Updates betaChi (area s) ν) (g : Site → Rot 2) :
    (reweight ν.toMeasure (changeWeight betaChi (area s) g)).map (turn (area s) g) =
      ν.toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_turn _ _).aemeasurable F.continuous.aestronglyMeasurable,
    integral_reweight (fun σ => (changeWeight_pos betaChi (area s) g σ).le)]
  have hc : Continuous (fun σ => F (turn (area s) g σ) * changeWeight betaChi (area s) g σ) :=
    (F.continuous.comp (continuous_turn (area s) g)).mul
      (changeWeight betaChi (area s) g).continuous
  rw [h.integral (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    h.integral (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (.of_forall fun σ =>
    (integral_update_turn betaChi (area s) g σ F.toContinuousMap).symm)

def Ratio (x y : Row s) (F : Config → ℝ) : Prop :=
  ∀ {ν : ProbabilityMeasure Config}, Updates betaChi (area s) ν →
    ∀ {t : Finset Bit}, Disjoint s t → ∀ z : Row t,
    ν.toMeasure.real (hit y ∩ hit z) = ∫ σ in hit x ∩ hit z, pair F σ ∂ν.toMeasure

theorem ratio (x y : Row s) :
    ∃ F : Config → ℝ, Continuous F ∧ DependsOn F (lower 0 0) ∧
      (∀ σ, 0 < F σ) ∧ Ratio x y F := by
  obtain ⟨g,hg⟩ := Sends.all x y
  refine ⟨sideFactor s g,sideFactor_continuous ..,sideFactor_depends ..,sideFactor_pos s g,fun {ν} h {t} ht z => ?_⟩
  let P := (hit y ∩ hit z).indicator (fun _ => (1:ℝ))
  have hp : Measurable P :=
    measurable_const.indicator ((measurable_hit y).inter (measurable_hit z))
  have hu : (∫ σ, P σ ∂ν.toMeasure) = ∫ σ, P (turn (area s) g σ) *
      changeWeight betaChi (area s) g σ ∂ν.toMeasure := by
    refine Eq.trans ?_ (integral_reweight (μ := ν.toMeasure)
      (fun σ => (changeWeight_pos betaChi (area s) g σ).le) (fun σ => P (turn (area s) g σ)))
    rw [← integral_map (continuous_turn _ _).aemeasurable hp.aestronglyMeasurable,rotated h]
  have hv : (∫ σ, P σ ∂ν.toMeasure) = ν.toMeasure.real (hit y ∩ hit z) := by
    unfold P
    rw [integral_indicator ((measurable_hit y).inter (measurable_hit z)),setIntegral_const,
      smul_eq_mul,mul_one]
  rw [← hv,hu,← integral_indicator ((measurable_hit x).inter (measurable_hit z))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [P]
  by_cases he : σ ∈ hit x ∩ hit z
  · rw [indicator_of_mem ((hg ht z σ).mpr he),indicator_of_mem he,one_mul,sideFactor_pair]
  rw [indicator_of_notMem (mt (hg ht z σ).mp he),indicator_of_notMem he,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
