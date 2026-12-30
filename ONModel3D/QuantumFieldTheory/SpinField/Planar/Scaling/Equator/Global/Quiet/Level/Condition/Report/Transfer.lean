module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Power
import Mathlib.Tactic.Ring

/-! Event control for a conditional information density after a white
panel. Reveal the panel sites as exact spins on the outer side and
subtract two further information densities. Both negative terms have
normalized exponentials, independently of the panel precision. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Report

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Sheet
open Equator.Window.Ramp
open White (Sample record signal measurable_record continuous_signal)
open Budget.Centered (increment logDensity loss tag_site)
open Equator.Window.Bridge (tags)

variable {ν : Channel.State} {X Z C δ : ℝ} {U J P T : Finset Site} {Y : Panel}

private theorem finite (ν : Channel.State) (X : ℝ) (U J P T : Finset Site) (Y : Panel) :
    Integrable (increment ν X U J P T Y) (White.law ν X) :=
  (((White.log_integrable ..).add (White.log_integrable ..)).sub
    (White.log_integrable ..)).sub (White.log_integrable ..)

private def reset (X Z : ℝ) (p : Sample) : Sample :=
  record Z (p.1,fun j => p.2 j - signal X j p.1)

private theorem reset_preserving (ν : Channel.State) (X Z : ℝ) :
    MeasurePreserving (reset X Z) (White.law ν X) (White.law ν Z) := by
  have hm : Measurable (reset X Z) :=
    (measurable_record Z).comp (measurable_fst.prodMk (Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_snd).sub
        ((continuous_signal X j).measurable.comp measurable_fst)))
  refine ⟨hm,?_⟩
  have he : reset X Z ∘ record X = record Z := by
    funext p
    simp [reset,record]
  rw [White.law,Measure.map_map hm (measurable_record X),he]
  rfl

theorem blank_scale (Z : ℝ) (h : Tame (White.law ν X) (increment ν X U J P T blank) C δ) :
    Tame (White.law ν Z) (increment ν Z U J P T blank) C δ := by
  refine Tame.pull (reset_preserving ν X Z) (finite ..) ?_
  have he : (fun p => increment ν Z U J P T blank (reset X Z p)) =
      increment ν X U J P T blank := by
    funext p
    simp only [increment,blank_tags,logDensity,White.density,White.weight,sum_empty,reset,
      White.fill,record]
  rw [he]
  exact h

private theorem augmented (ν : Channel.State) (X : ℝ) (U J P T : Finset Site) (Y : Panel)
    (p : Sample) :
    increment ν X U J P T Y p = increment ν X U J P (T ∪ Y.support) blank p +
      rest ν X U J P ∅ Y p + -increment ν X U (J ∪ T) P Y.support Y p := by
  have h₁ := known (ν := ν) (X := X) (U := U)
    (tag_site (Y := Y) (subset_union_right : Y.support ⊆ J ∪ P ∪ T ∪ Y.support)) p
  have h₂ := known (ν := ν) (X := X) (U := U)
    (tag_site (Y := Y) (subset_union_right : Y.support ⊆ J ∪ T ∪ Y.support)) p
  simp only [increment,rest,loss,blank_tags,union_empty,← union_assoc,
    show J ∪ T ∪ P = J ∪ P ∪ T from union_right_comm ..,h₁,h₂]
  ring

theorem panel_tame (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (ht : T ⊆ U) (hy : Y.support ⊆ U)
    (hd : Disjoint P Y.support) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (h : Tame (White.law ν X) (increment ν X U J P (T ∪ Y.support) blank) C δ) :
    Tame (White.law ν Z) (increment ν Z U J P T Y) (C+2+2) δ := by
  have hr := (rest_bound (X := Z) hν hj hp (empty_subset _) hy).tame.mono le_rfl zero_le_two hδ' hδ
  have hn := (negative (X := Z) hν (union_subset hj ht) hp hy hy hd).tame.mono
    le_rfl zero_le_two hδ' hδ
  rw [show increment ν Z U J P T Y = _ from funext (augmented ν Z U J P T Y)]
  exact ((blank_scale Z h).add hr).add hn

theorem panel_moment (h : Tame (White.law ν X) (increment ν X U J P T Y) C δ)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1) :
    let F := fun p => max (increment ν X U J P T Y p) 0 ^ (1+δ)
    Integrable F (White.law ν X) ∧ (∫ p, F p ∂White.law ν X) ≤ powerCost C δ := by
  have hm : Measurable (increment ν X U J P T Y) :=
    ((((White.measurable_density ..).log).add (White.measurable_density ..).log).sub
      (White.measurable_density ..).log).sub (White.measurable_density ..).log
  exact power_moment (h.finite.sup (integrable_const (0:ℝ))) (hm.max measurable_const)
    (fun _ => le_max_right _ _) hc hδ hδ' h.event

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Report
end
