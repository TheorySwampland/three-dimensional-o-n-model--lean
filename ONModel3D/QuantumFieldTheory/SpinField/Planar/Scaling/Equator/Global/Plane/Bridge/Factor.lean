module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event

/-! # The exact change of weight splits over the two time layers -/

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

def sideFactor (s : Finset Bit) (g : Site → Rot 2) (σ : Config) : ℝ :=
  Real.sqrt (flatWeight betaChi 0 (area s) g σ) * front betaChi 0 (area s) g (flip 0 σ)

def pair (F : Config → ℝ) (σ : Config) : ℝ :=
  F (reindex (mirror 0 0) σ) * F σ

theorem continuous_pair {F : Config → ℝ} (hf : Continuous F) : Continuous (pair F) :=
  (hf.comp (reindex _).continuous).mul hf

theorem sideFactor_continuous (s : Finset Bit) (g : Site → Rot 2) :
    Continuous (sideFactor s g) :=
  (flatWeight ..).continuous.sqrt.mul ((front ..).continuous.comp (continuous_flip 0))

theorem sideFactor_pos (s : Finset Bit) (g : Site → Rot 2) (σ : Config) : 0 < sideFactor s g σ :=
  mul_pos (Real.sqrt_pos_of_pos (flatWeight_pos ..)) (front_pos ..)

theorem flip_eq (σ : Config) : reindex (mirror 0 0) σ = flip 0 σ := by
  funext i
  change σ (QFTInfra.LatticeMaximalCorrelation.axisReflection 0 (2*0) i) =
    σ (QFTInfra.LatticeMaximalCorrelation.axisReflection 0 0 i)
  rw [mul_zero]

theorem sideFactor_depends (s : Finset Bit) (g : Site → Rot 2) :
    DependsOn (sideFactor s g) (lower 0 0) := by
  intro σ τ he
  have h₁ := depends_flatWeight betaChi (area_plane s) g
    (fun i hi => he i (show i 0 ≤ 0 from le_of_eq hi))
  have hu (i : Site) (hi : i ∈ area s) :
      i ∈ upper 0 0 ∧ i + Pi.single 0 1 ∈ upper 0 0 := by
    have hz : i 0 = 0 := area_plane _ hi
    simp [upper,hz]
  have h₂ : front betaChi 0 (area s) g (flip 0 σ) =
      front betaChi 0 (area s) g (flip 0 τ) := by
    apply depends_front betaChi 0 g hu
    intro i hi
    rw [← flip_eq,← flip_eq]
    apply he (mirror 0 0 i)
    change mirror 0 0 i 0 ≤ 0
    change 0 ≤ i 0 at hi
    rw [Stiffness.Markov.mirror_apply]
    omega
  rw [sideFactor,sideFactor,h₁,h₂]

theorem sideFactor_pair (s : Finset Bit) (g : Site → Rot 2) (σ : Config) :
    pair (sideFactor s g) σ = changeWeight betaChi (area s) g σ := by
  have he := depends_flatWeight betaChi (area_plane s) g
    (fun i hi => flip_plane (N := 2) 0 σ hi)
  rw [pair,sideFactor,sideFactor,flip_eq,he,CenterPlane.flip_flip,changeWeight_factor betaChi (area_plane s)]
  simp only [ContinuousMap.mul_apply,reflected_apply]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (flatWeight_pos ..).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
