module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Exterior.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch

/-! # Noisy finite panels with one infinite side

A bounded exterior test is first projected onto the finite wall.
For a bounded interior test, a Gibbs update represents its full
exterior prediction and keeps the same error bound. -/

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

theorem far (hν : IsFreeBoundaryState betaChi ν) (hs : Y.support ⊆ A)
    (ha : A ⊆ D) (hb : B = neighborhood D \ D) (hd : 0 < d)
    (hc : Report.Layer.cmi ν ∅ B A ≤ (panelCost ν X Y B).toReal + d^4/8)
    (hf : Test F 1) (hF : DependsOn F (D : Set Site)ᶜ) :
    ∃ (Z : Ω → ℝ) (q : Report.Gaussian.Table (Coord Y) → ℝ),
      Test Z 1 ∧ Recovery.Prediction.Represents ν (A : Set Site) F Z ∧ Test q 1 ∧
      (∫ σ, |Z σ - Report.Gaussian.smooth q (vector X Y σ)| ∂ν.toMeasure) ≤ d := by
  subst B
  obtain ⟨G,hg,hG,he⟩ := reduce hν ha hf hF
  have hh : Disjoint A (neighborhood D \ D) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (ha hx)
  obtain ⟨Z,q,hz,hr,hq,hl⟩ := Panel.predict hν hs hh hd hc hg hG
  exact ⟨Z,q,hz,fun U hu hU => (he U hu hU).trans (hr U hu hU),hq,hl⟩

theorem near (hν : IsFreeBoundaryState betaChi ν) (hs : Y.support ⊆ A)
    (ha : neighborhood D \ D ⊆ A) (ha' : Disjoint A D) (hb : B ⊆ D)
    (hd : 0 < d)
    (hc : Report.Layer.cmi ν ∅ B A ≤ (panelCost ν X Y B).toReal + d^4/8)
    (hf : Test F 1) (hF : DependsOn F (B : Set Site)) :
    ∃ (Z : Ω → ℝ) (q : Report.Gaussian.Table (Coord Y) → ℝ),
      Test Z 1 ∧ Recovery.Prediction.Represents ν (D : Set Site)ᶜ F Z ∧ Test q 1 ∧
      (∫ σ, |Z σ - Report.Gaussian.smooth q (vector X Y σ)| ∂ν.toMeasure) ≤ d := by
  obtain ⟨hU,hU',he⟩ := update hν hf (hF.mono (Finset.coe_subset.mpr hb))
  obtain ⟨Z,q,hz,hr,hq,hl⟩ := Panel.predict hν hs (Disjoint.mono_right hb ha') hd hc hf hF
  refine ⟨gibbsAverage D F,q,hU,he,hq,?_⟩
  have hA : (A : Set Site) ⊆ (D : Set Site)ᶜ :=
    fun _ hx hy => Finset.disjoint_left.mp ha' hx hy
  have he' : Represents ν (A : Set Site) F (gibbsAverage D F) :=
    fun U hu h => he U hu (h.mono hA)
  have hg : Test (fun σ => Report.Gaussian.smooth q (vector X Y σ)) 1 :=
    (Report.Gaussian.smooth_test hq).comp (Report.White.Predict.continuous_vector X Y).measurable
  have hG : DependsOn (fun σ => Report.Gaussian.smooth q (vector X Y σ)) (A : Set Site) := by
    intro σ τ hh
    exact congrArg (Report.Gaussian.smooth q)
      (((Report.White.Predict.vector_dependsOn X Y).mono (Finset.coe_subset.mpr hs)) hh)
  exact (contraction hU hz hg (hU'.mono (Finset.coe_subset.mpr ha)) hG he' hr).trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Exterior
end
