module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.StatisticalMechanics.GibbsLimit

/-! # Reading a conditional expectation on a physical wall

Disintegration provides a bounded test of the finite record. A Gibbs
update of an interior reading uses only the exterior neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Exterior

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord vector)
open Gap.Report (Test)
open Recovery.Layer (panelCost)
open Recovery.Prediction (Represents)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A B D : Finset Site} {Y : Ramp.Panel}
    {X d : ℝ} {F G H : Ω → ℝ}

open LayerBridge.Exterior (read continuous_read)

theorem record (ν : ProbabilityMeasure Ω) (B : Finset Site) (hf : Test F 1) :
    ∃ G : Ω → ℝ, Test G 1 ∧ DependsOn G (B : Set Site) ∧ Represents ν (B : Set Site) F G := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let : Nonempty Ω := ⟨τ⟩
  let R := read (N := 2) B
  have hr : Measurable R := (continuous_read B).measurable
  let κ := condDistrib id R ν.toMeasure
  let g (u : Pattern 2 B) := ∫ σ, F σ ∂κ u
  have hg : Test g 1 := hf.averaged κ
  refine ⟨g ∘ R,hg.comp hr,?_,?_⟩
  · intro σ τ he
    exact congrArg g (funext fun i => he i.val i.property)
  intro U hu hU
  have hw := hu.comp (continuous_fill B τ).measurable
  have hh := Gap.Report.disintegrate (μ := ν.toMeasure) measurable_id hr hf hw
  rw [integral_map hr.aemeasurable (hg.mul hw).1.aestronglyMeasurable] at hh
  simpa only [g,κ,R,Function.comp_apply,id_eq,Panel.fill hU] using hh

theorem update (hν : IsFreeBoundaryState betaChi ν) (hf : Test F 1)
    (hF : DependsOn F (D : Set Site)) :
    Test (gibbsAverage D F) 1 ∧
      DependsOn (gibbsAverage D F) (↑(neighborhood D \ D) : Set Site) ∧
      Represents ν (D : Set Site)ᶜ F (gibbsAverage D F) := by
  have hF' : IsBoundedObservable F := ⟨hf.1,1,hf.2⟩
  refine ⟨⟨(hF'.gibbsAverage D).1,fun σ => hf.mean (updateLaw betaChi D σ).toMeasure⟩,?_,?_⟩
  · refine (gibbsAverage_dependsOn hf.1 hF D).mono ?_
    intro x hx
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h).resolve_left h',h'⟩
  intro U hu hU
  have hU' : IsBoundedObservable U := ⟨hu.1,1,hu.2⟩
  refine (integral_gibbsAverage_mul (free_isGibbs hν) hF' hU' ?_).symm
  intro σ η
  exact hU fun x hx => by simp [fillRegion,show x ∉ D from hx]

theorem reduce (hν : IsFreeBoundaryState betaChi ν) (hA : A ⊆ D)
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
    _ = ∫ σ, F σ * gibbsAverage D U σ ∂ν.toMeasure := by
      simpa only [mul_comm] using he F hf hF
    _ = ∫ σ, G σ * gibbsAverage D U σ ∂ν.toMeasure := hr _ ht hT
    _ = _ := by simpa only [mul_comm] using (he G hg hG').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Exterior
end
