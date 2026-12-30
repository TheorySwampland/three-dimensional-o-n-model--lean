module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Weight
import Mathlib.Tactic.Ring

/-! Eliminating the last cell of a stage computes its expectation by
the local update. Exterior observables have unchanged expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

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

theorem stage_erase (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R) (hi : i ∈ S)
    (hiu : i ∈ box u) (he : ∀ j ∈ S.erase i, rank u t j < rank u t i)
    (he' : (future R u t i).erase i = box u \ S) (y z : Word A R)
    {F : Ω → ℝ} (hF : IsBoundedObservable F) (hs : Past L u S F) :
    (∫ σ, stageRatio P μ u t S y z σ * F σ ∂P.posterior ν R z) =
      ∫ σ, stageRatio P μ u t (S.erase i) y z σ *
        cellMean P μ t (future R u t i) i y F σ ∂P.posterior ν R z := by
  have hi' := self_future u t (Critical.Cut.box_subset hu hiu)
  obtain ⟨hm,B,hB⟩ := (stageRatio_bounded h μ u t S y z).mul hF
  have hf : Test (fun σ => stageRatio P μ u t S y z σ * F σ) B := ⟨hm,hB⟩
  have hg := (stageRatio_bounded h μ u t (S.erase i) y z).mul hF
  rw [← posterior_stays hν P (future R u t i) z hf]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  simp only [stageRatio_split P μ u t hi y z,mul_assoc]
  have hh (a b : Ω) (hab : ∀ w, index 0 L w ∉ (future R u t i).erase i → a w = b w) :
      stageRatio P μ u t (S.erase i) y z a * F a =
        stageRatio P μ u t (S.erase i) y z b * F b :=
    congrArg₂ (· * ·) (stageRatio_earlier P μ he y z (fun w hw =>
      hab w fun hv => hw (mem_erase.mp hv).2)) (hs a b (he' ▸ hab))
  rw [redraw_ratio h μ t hi' (future_subset R u t i) y z σ hg hh,cellMean,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have heq : stageRatio P μ u t (S.erase i) y z (fillRegion (tile 0 L i) σ ξ) =
      stageRatio P μ u t (S.erase i) y z σ :=
    stageRatio_earlier P μ he y z fun w hw => dite_eq_right
      (fun hv => hw ((Block.mem_tile.mp hv).symm ▸ hi'))
  dsimp only
  rw [heq]
  ring

theorem stage_exterior (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R)
    (hS : Stage u t S) (y z : Word A R) {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ σ τ, (∀ w, index 0 L w ∉ box u → σ w = τ w) → F σ = F τ) :
    (∫ σ, stageRatio P μ u t S y z σ * F σ ∂P.posterior ν R z) =
      ∫ σ, F σ ∂P.posterior ν R z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp only [stageRatio_empty,one_mul]
    obtain ⟨i,hi,hprev,he,he'⟩ := hS.last hn hu
    have hiu := hS.1 hi
    have hi' := self_future u t (Critical.Cut.box_subset hu hiu)
    have hp : Past L u S F := fun σ τ hx => hs σ τ fun w hw => hx w fun h => hw (mem_sdiff.mp h).1
    have hcell (σ τ : Ω) (hx : ∀ w, index 0 L w ≠ i → σ w = τ w) :=
      hs σ τ fun w hw => hx w fun heq => hw (heq.symm ▸ hiu)
    rw [stage_erase hν h μ hu hi hiu he he' y z hF hp,cellMean_fixed h μ t hi' y hcell]
    exact ih _ (erase_ssubset hi) hprev

theorem stage_mean (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ] (hu : u ≤ R)
    (hS : Stage u t S) (y z : Word A R) :
    (∫ σ, stageRatio P μ u t S y z σ ∂P.posterior ν R z) = 1 := by
  have hf : IsBoundedObservable (fun _ : Ω => (1:ℝ)) :=
    ⟨measurable_const,1,fun _ => abs_one.le⟩
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    stage_exterior hν h μ hu hS y z hf (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
