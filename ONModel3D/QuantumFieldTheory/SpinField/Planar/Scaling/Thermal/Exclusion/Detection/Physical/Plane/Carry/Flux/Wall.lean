module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Reading

/-! Shrink the translation test after the exterior radius and
the desired precision have been fixed. The resulting estimate
holds on the full angular wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open Stress.Fixed.Shell (mirror_smul)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (rescale shell_scale shell_linear stencil_price)
open Wall.Separation.Patch.Analytic.Parallel.Experiment renaming Window → Cutoff
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}
variable {Z : Experiment ι}

theorem defect_price (hu : 0 < Z.unit) (hn : Tendsto Z.N l atTop)
    (hA : 0 < A) (hC : 0 < C) (hL : 0 < L)
    (hx : Widths l Z.N p A X) (ht : ∀ j, Widths l Z.N 3 C (Z.T j)) :
    ∃ m : ℕ, ∃ B > (0:ℝ), ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ f, Annular s L f →
      Price (steps l) (Z.N ∘ Prod.snd) s m B (defect Z.N Z.unit Z.T X s f) := by
  obtain ⟨m,E,hE,he⟩ := step_price Current.bounded_twist hn ⟨p,A,hA,hx⟩
  obtain ⟨F,hF,hf⟩ := stencil_price Current.bounded_twist hu hn hL hA hC hx ht
  refine ⟨max m (p+4),E+F,by positivity,?_⟩
  rintro s ⟨hs,hs'⟩ f h
  have hj : Tendsto Prod.snd (steps l) l := tendsto_snd.mono_left curry_le_prod
  have h₁ : Price (steps l) (Z.N ∘ Prod.snd) s m E
      (fun z => step z.1 (Z.N z.2) 2 (X z.2)) := he _ hs hs'
  have h₂ : Price (steps l) (Z.N ∘ Prod.snd) s (p+4) F
      (fun z => localAction Z.N Z.unit Z.T X s f z.2) := hj.eventually (hf s hs hs' _ h)
  exact (h₁.raise hs hs' (le_max_left ..)).sub
    (h₂.raise hs hs' (le_max_right ..)) (hn.comp hj) hs

theorem Reflected.wall (h : Reflected l Z.N Z.unit Z.T X)
    (hu : 0 < Z.unit) (hn : Tendsto Z.N l atTop) (hA : 0 < A) (hC : 0 < C)
    (hx : Widths l Z.N p A X) (ht : ∀ j, Widths l Z.N 3 C (Z.T j)) :
    Accurate l Z.N Z.unit Z.T X := by
  obtain ⟨L,hL,D,hD,hf⟩ := h
  obtain ⟨m,B,hB,hp⟩ := defect_price hu hn hA hC hL hx ht
  have hj : Tendsto Prod.snd (steps l) l := tendsto_snd.mono_left curry_le_prod
  have hn' := hn.comp hj
  obtain ⟨E,hE,he⟩ := enlargement hn' hB hD m
  intro r hr ε hε
  obtain ⟨F,hF,ht⟩ := detect_at hn' hE hr m
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioc (0:ℝ) 1 ∧
      s ∈ Set.Ioo 0 (r/4/D) ∧ s ∈ Set.Ioo 0 (ε/F/D) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos,Ioo_mem_nhdsGT (show 0 < r/4/D by positivity),
      Ioo_mem_nhdsGT (show 0 < ε/F/D by positivity)] with s hs hs' hs''
    exact ⟨hs,hs',hs''⟩
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := (hf.and_eventually hsmall).exists
  obtain ⟨f,hg,q,hq,hv⟩ := hs
  have hq' : q < r/4 := hq.2.trans_lt ((lt_div_iff₀' hD).mp h₂.2)
  have hq'' : F*q ≤ ε :=
    (le_div_iff₀' hF).mp (hq.2.trans ((lt_div_iff₀' hD).mp h₃.2).le)
  refine ⟨s,⟨h₁.1,by linarith only [hq.1,hq',hr]⟩,f,hg.toWindow,?_⟩
  exact (ht q ⟨h₁.1.trans_le hq.1,hq'⟩ _ (he s h₁.1 q hq _ (hp s h₁ f hg)) hv).mono
    fun _ hi => hi.trans hq''

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
