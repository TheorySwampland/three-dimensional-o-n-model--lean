module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Exterior
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weighted ordered completion is a probability kernel in each pair
of reports. It preserves exterior readings exactly. -/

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

namespace Exterior

variable (e : Exterior ν P R u)

def updated (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (t : ℕ) (y z : Word A R) :=
  (e.post z).toMeasure.withDensity fun σ =>
    ENNReal.ofReal (stageRatio P μ u t (box u) y z σ)

theorem prob (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (hu : u ≤ R) (t : ℕ) (y z : Word A R) : IsProbabilityMeasure (e.updated μ t y z) := by
  obtain ⟨hm,B,hB⟩ := stageRatio_bounded h μ u t (box u) y z
  have hf : Test (stageRatio P μ u t (box u) y z) B := ⟨hm,hB⟩
  refine ⟨?_⟩
  rw [updated,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable _) (.of_forall fun σ =>
      (stageRatio_pos h μ u t (box u) y z σ).le),
    e.mean hν h μ hu (stage_full u t),ENNReal.ofReal_one]

theorem integral (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (y z : Word A R) (F : Ω → ℝ) :
    (∫ σ, F σ ∂e.updated μ t y z) =
    ∫ σ, stageRatio P μ u t (box u) y z σ * F σ ∂(e.post z).toMeasure := by
  rw [updated,integral_withDensity_eq_integral_toReal_smul
    (stageRatio_bounded h μ u t (box u) y z).1.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (stageRatio_pos h μ u t (box u) y z σ).le])

theorem preserve (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (hu : u ≤ R) (t : ℕ) (y z : Word A R) {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → F σ = F τ) :
    (∫ σ, F σ ∂e.updated μ t y z) = ∫ σ, F σ ∂(e.post z).toMeasure := by
  rw [e.integral h]
  exact e.stays hν h μ hu (stage_full u t) y z hF hs

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
