module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.ProductTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reset
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reset

/-! Equality on products of local angular readings identifies the
joint law of all retained spins and all refreshed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Equator.Prior.Volume (haar integrable)
open scoped Topology

variable {S J T A B : Finset Site} {X Y Z R : Reading} {ε : ℝ}

theorem redraw_products {μ : Measure Spin} [IsFiniteMeasure μ]
    (hp : ∀ X Y : Reading, Valid X → Valid Y → DependsOn X (A : Set Site) →
      DependsOn Y (S : Set Site) →
      (∫ σ, X σ * Y σ ∂μ) = ∫ σ, X σ * predictOld J Y σ ∂vacuum)
    (hx : Valid X) (hd : DependsOn X ((A ∪ S : Finset Site) : Set Site)) :
    (∫ σ, X σ ∂μ) = ∫ σ, average (S : Set Site)ᶜ J X σ ∂vacuum := by
  classical
  obtain ⟨ξ⟩ := nonempty_of_isProbabilityMeasure vacuum
  let a := capture A ξ
  let b := capture S ξ
  have ha : Measurable a := capture_measurable _ _
  have hb : Measurable b := capture_measurable _ _
  let F := fun σ => (a σ,b σ)
  let G := fun z : Spin × Spin => (a z.1,b z.2)
  have hf : Measurable F := ha.prodMk hb
  have hg : Measurable G := (ha.comp measurable_fst).prodMk (hb.comp measurable_snd)
  have hh : μ.map F = (jointDraw J).map G := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    unfold F G
    rw [rectangle ha hb hs ht,rectangle (X := fun z : Spin × Spin => a z.1) (Y := fun z => b z.2)
      (ha.comp measurable_fst) (hb.comp measurable_snd) hs ht]
    have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    have h₁ := hv.mask (ha hs)
    have h₂ := hv.mask (hb ht)
    refine (hp _ _ h₁ h₂ ?_ ?_).trans (joint_pair J h₁ h₂).symm
    · intro σ τ he
      exact congrArg (s.indicator (fun _ => (1:ℝ))) (capture_depends A ξ he)
    · intro σ τ he
      exact congrArg (t.indicator (fun _ => (1:ℝ))) (capture_depends S ξ he)
  let H := (S : Set Site)ᶜ
  let f := X ∘ paste H
  have h₀ : Measurable f := hx.1.comp (paste_measurable H)
  have h₁ (σ τ : Spin) : f (a σ,b τ) = X (paste H (σ,τ)) := by
    refine hd fun x h => ?_
    by_cases h' : x ∈ S
    · simp [b,capture,paste,keep,H,h']
    have h'' : x ∈ A := (Finset.mem_union.mp h).resolve_right h'
    simp [a,capture,paste,keep,H,h',h'']
  have h₂ (σ : Spin) : f (F σ) = X σ := by
    have h' : paste H (σ,σ) = σ := by
      funext x
      by_cases hu : x ∈ H <;> simp [paste,keep,hu]
    exact (h₁ σ σ).trans (congrArg X h')
  have he := congrArg (fun ν => ∫ z, f z ∂ν) hh
  rw [integral_map hf.aemeasurable h₀.aestronglyMeasurable,
      integral_map hg.aemeasurable h₀.aestronglyMeasurable] at he
  simp_rw [h₂,G,h₁] at he
  refine he.trans ?_
  have hr := integral_resample vacuum H J hx
  rw [resample,integral_map (paste_measurable H).aemeasurable hx.1.aestronglyMeasurable] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
