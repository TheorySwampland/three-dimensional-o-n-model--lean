module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Exterior.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update

/-! Sampling a Gibbs wall at the actual temperature.
An exterior test compresses to the wall and an interior update
already depends only on that wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics
open Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord vector)
open Gap.Report (Test)
open Recovery.Block.Exterior (record)
open Recovery.Prediction (Represents)
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {ν : ProbabilityMeasure Ω} {A B D : Finset Site} {Y : Ramp.Panel}
    {X d : ℝ} {F G H : Ω → ℝ}

theorem update (hν : IsFreeBoundaryState β ν) (hf : Test F 1)
    (hF : DependsOn F (D : Set Site)) :
    Test (Detect.gibbsAverage β D F) 1 ∧
      DependsOn (Detect.gibbsAverage β D F) (↑(neighborhood D \ D) : Set Site) ∧
      Represents ν (D : Set Site)ᶜ F (Detect.gibbsAverage β D F) := by
  have hF' : IsBoundedObservable F := ⟨hf.1,1,hf.2⟩
  refine ⟨⟨(Detect.bounded_update (β := β) hF' D).1,fun σ => hf.mean (updateLaw β D σ).toMeasure⟩,?_,?_⟩
  · refine (Detect.gibbsAverage_dependsOn (β := β) hf.1 hF D).mono ?_
    intro x hx
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h).resolve_left h',h'⟩
  intro U hu hU
  have hU' : IsBoundedObservable U := ⟨hu.1,1,hu.2⟩
  refine (Detect.integral_gibbsAverage_mul (free_isGibbs hν) hF' hU' ?_).symm
  intro σ η
  exact hU fun x hx => by simp [fillRegion,show x ∉ D from hx]

theorem reduce (hν : IsFreeBoundaryState β ν) (hA : A ⊆ D)
    (hf : Test F 1) (hF : DependsOn F (D : Set Site)ᶜ) :
    ∃ G : Ω → ℝ, Test G 1 ∧ DependsOn G (↑(neighborhood D \ D) : Set Site) ∧
      Represents ν (A : Set Site) F G := by
  obtain ⟨G,hg,hG,hr⟩ := record ν (neighborhood D \ D) hf
  refine ⟨G,hg,hG,?_⟩
  intro U hu hU
  obtain ⟨ht,hT,he⟩ := update hν hu (hU.mono (Finset.coe_subset.mpr hA))
  have hG' : DependsOn G (D : Set Site)ᶜ :=
    hG.mono fun _ h => (Finset.mem_sdiff.mp h).2
  calc
    _ = ∫ σ, F σ * Detect.gibbsAverage β D U σ ∂ν.toMeasure := by
      simpa only [mul_comm] using he F hf hF
    _ = ∫ σ, G σ * Detect.gibbsAverage β D U σ ∂ν.toMeasure := hr _ ht hT
    _ = _ := by simpa only [mul_comm] using (he G hg hG').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
