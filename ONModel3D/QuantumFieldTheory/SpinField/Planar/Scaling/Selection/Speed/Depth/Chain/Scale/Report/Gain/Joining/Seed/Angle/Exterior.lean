module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Identity
import Mathlib.Tactic.Ring

/-! After conditioning on the fine report, the tilt that still
depends on spins is supported outside the resampled region. All
local densities are computed with the weighted joint sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial

structure Exterior (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (R u : ℕ) where
  post : Word A R → ProbabilityMeasure Ω
  density : Word A R → Ω → ℝ
  bound : ∀ z, IsBoundedObservable (density z)
  outside : ∀ z σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → density z σ = density z τ
  law : ∀ z (F : Ω → ℝ), (∫ σ, F σ ∂(post z).toMeasure) =
    ∫ σ, density z σ * F σ ∂P.posterior ν R z

namespace Exterior

variable (e : Exterior ν P R u)

theorem erase (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R) (hi : i ∈ S)
    (hiu : i ∈ box u) (he : ∀ j ∈ S.erase i, rank u t j < rank u t i)
    (he' : (future R u t i).erase i = box u \ S) (y z : Word A R)
    {F : Ω → ℝ} (hF : IsBoundedObservable F) (hs : Past L u S F) :
    (∫ σ, stageRatio P μ u t S y z σ * F σ ∂(e.post z).toMeasure) =
      ∫ σ, stageRatio P μ u t (S.erase i) y z σ *
        cellMean P μ t (future R u t i) i y F σ ∂(e.post z).toMeasure := by
  have hp : Past L u S (fun σ => e.density z σ * F σ) := fun σ τ hx =>
    congrArg₂ (· * ·) (e.outside z σ τ fun w hw => hx w fun h => hw (mem_sdiff.mp h).1) (hs σ τ hx)
  have hc (σ : Ω) :
      cellMean P μ t (future R u t i) i y (fun τ => e.density z τ * F τ) σ =
      e.density z σ * cellMean P μ t (future R u t i) i y F σ := by
    rw [cellMean,cellMean,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have heq : e.density z (fillRegion (tile 0 L i) σ ξ) = e.density z σ :=
      e.outside z _ _ fun w hw => dite_eq_right (fun hv => hw ((Block.mem_tile.mp hv).symm ▸ hiu))
    dsimp only
    rw [heq,mul_left_comm]
  have swap (σ : Ω) (a b : ℝ) : e.density z σ * (a*b) = a*(e.density z σ*b) := mul_left_comm _ _ _
  rw [e.law,e.law]
  simpa only [hc,swap] using
    stage_erase hν h μ hu hi hiu he he' y z ((e.bound z).mul hF) hp

theorem stays (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R)
    (hS : Stage u t S) (y z : Word A R) {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → F σ = F τ) :
    (∫ σ, stageRatio P μ u t S y z σ * F σ ∂(e.post z).toMeasure) =
      ∫ σ, F σ ∂(e.post z).toMeasure := by
  have swap (σ : Ω) (a b : ℝ) : e.density z σ * (a*b) = a*(e.density z σ*b) := mul_left_comm _ _ _
  rw [e.law,e.law]
  simpa only [swap] using
    stage_exterior hν h μ hu hS y z ((e.bound z).mul hF)
      (fun σ τ hx => congrArg₂ (· * ·) (e.outside z σ τ hx) (hs σ τ hx))

theorem mean (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R)
    (hS : Stage u t S) (y z : Word A R) :
    (∫ σ, stageRatio P μ u t S y z σ ∂(e.post z).toMeasure) = 1 := by
  have hf : IsBoundedObservable (fun _ : Ω => (1:ℝ)) := ⟨measurable_const,1,fun _ => abs_one.le⟩
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    e.stays hν h μ hu hS y z hf (fun _ _ _ => rfl)

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
