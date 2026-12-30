module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Partition
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The three-layer likelihood ratio for a pair of digit events at an arbitrary coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge

open Filter MeasureTheory Set
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open CenterPlane
open UniqueCFT.Entropy
open Equator.Plane (Bit data layer block)
open Equator.Plane.Bridge (Config Row hit area observed_hit measurable_hit agree entry pair
  continuous_pair decompose)
open Stiffness.Markov (level lower upper given mirror reindex)
open scoped Topology

open Equator.Plane.Bridge (area_plane flip_eq Sends)
open PhaseDiagram.Pressure LayerBridge.Surface

variable (β : ℝ) {s : Finset Bit} {ν : ProbabilityMeasure Config}

def sideFactor (s : Finset Bit) (g : Site → Rot 2) (σ : Config) : ℝ :=
  Real.sqrt (flatWeight β 0 (area s) g σ) * front β 0 (area s) g (flip 0 σ)

theorem sideFactor_continuous (s : Finset Bit) (g : Site → Rot 2) :
    Continuous (sideFactor β s g) :=
  (flatWeight ..).continuous.sqrt.mul ((front ..).continuous.comp (continuous_flip 0))

theorem sideFactor_pos (s : Finset Bit) (g : Site → Rot 2) (σ : Config) : 0 < sideFactor β s g σ :=
  mul_pos (Real.sqrt_pos_of_pos (flatWeight_pos ..)) (front_pos ..)

theorem sideFactor_depends (s : Finset Bit) (g : Site → Rot 2) :
    DependsOn (sideFactor β s g) (lower 0 0) := by
  intro σ τ he
  have h₁ := depends_flatWeight β (area_plane s) g
    (fun i hi => he i (show i 0 ≤ 0 from le_of_eq hi))
  have hu (i : Site) (hi : i ∈ area s) :
      i ∈ upper 0 0 ∧ i + Pi.single 0 1 ∈ upper 0 0 := by
    have hz : i 0 = 0 := area_plane _ hi
    simp [upper,hz]
  have h₂ : front β 0 (area s) g (flip 0 σ) =
      front β 0 (area s) g (flip 0 τ) := by
    apply depends_front β 0 g hu
    intro i hi
    rw [← flip_eq,← flip_eq]
    apply he (mirror 0 0 i)
    change mirror 0 0 i 0 ≤ 0
    change 0 ≤ i 0 at hi
    rw [Stiffness.Markov.mirror_apply]
    omega
  rw [sideFactor,sideFactor,h₁,h₂]

theorem sideFactor_pair (s : Finset Bit) (g : Site → Rot 2) (σ : Config) :
    pair (sideFactor β s g) σ = changeWeight β (area s) g σ := by
  have he := depends_flatWeight β (area_plane s) g
    (fun i hi => flip_plane (N := 2) 0 σ hi)
  rw [pair,sideFactor,sideFactor,flip_eq,he,CenterPlane.flip_flip,changeWeight_factor β (area_plane s)]
  simp only [ContinuousMap.mul_apply,reflected_apply]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (flatWeight_pos ..).le]

theorem sample_updates (s : Finset Bit) :
    ∀ᶠ n in atTop, Updates β (area s) (sample β n) := by
  filter_upwards [eventually_subset_box (neighborhood (area s))] with n hn
  exact updates_iff.mpr (integral_resample_of_interior β hn 0 XY.aligned)

theorem rotated (h : Updates β (area s) ν) (g : Site → Rot 2) :
    (reweight ν.toMeasure (changeWeight β (area s) g)).map (turn (area s) g) =
      ν.toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_turn _ _).aemeasurable F.continuous.aestronglyMeasurable,
    integral_reweight (fun σ => (changeWeight_pos β (area s) g σ).le)]
  have hc : Continuous (fun σ => F (turn (area s) g σ) * changeWeight β (area s) g σ) :=
    (F.continuous.comp (continuous_turn (area s) g)).mul
      (changeWeight β (area s) g).continuous
  rw [h.integral (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    h.integral (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (.of_forall fun σ =>
    (integral_update_turn β (area s) g σ F.toContinuousMap).symm)

def Ratio (x y : Row s) (F : Config → ℝ) : Prop :=
  ∀ {ν : ProbabilityMeasure Config}, Updates β (area s) ν →
    ∀ {t : Finset Bit}, Disjoint s t → ∀ z : Row t,
    ν.toMeasure.real (hit y ∩ hit z) = ∫ σ in hit x ∩ hit z, pair F σ ∂ν.toMeasure

theorem ratio (x y : Row s) :
    ∃ F : Config → ℝ, Continuous F ∧ DependsOn F (lower 0 0) ∧
      (∀ σ, 0 < F σ) ∧ Ratio β x y F := by
  obtain ⟨g,hg⟩ := Sends.all x y
  refine ⟨sideFactor β s g,sideFactor_continuous ..,sideFactor_depends ..,sideFactor_pos β s g,fun {ν} h {t} ht z => ?_⟩
  let P := (hit y ∩ hit z).indicator (fun _ => (1:ℝ))
  have hp : Measurable P :=
    measurable_const.indicator ((measurable_hit y).inter (measurable_hit z))
  have hu : (∫ σ, P σ ∂ν.toMeasure) = ∫ σ, P (turn (area s) g σ) *
      changeWeight β (area s) g σ ∂ν.toMeasure := by
    refine Eq.trans ?_ (integral_reweight (μ := ν.toMeasure)
      (fun σ => (changeWeight_pos β (area s) g σ).le) (fun σ => P (turn (area s) g σ)))
    rw [← integral_map (continuous_turn _ _).aemeasurable hp.aestronglyMeasurable,rotated β h]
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge
end
