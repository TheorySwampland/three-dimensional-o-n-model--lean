module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Fiber

/-! # Selecting one family of centers measurably -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable {Ω I Ξ Y : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Ξ]
  [MeasurableSpace Y] [Countable I] [MeasurableSingletonClass I] {μ : Measure Ω} [SFinite μ]
  {S : Ω → Finset I} {ρ : ℝ} {π : ProbabilityMeasure Ξ} {record : Ω × I → Ξ}

theorem Palm.product_left (h : Palm μ S ρ π record) (ν : ProbabilityMeasure Y) :
    Palm (ν.toMeasure.prod μ) (fun p => S p.2) ρ (ν.prod π)
      (fun p => (p.1.1,record (p.1.2,p.2))) := by
  refine Palm.fiber ν (fun _ => S) (fun _ => record) (fun _ => h) h.positive ?_ ?_
  · exact (measurable_fst.snd.prodMk measurable_snd) h.measurable
  · exact measurable_fst.fst.prodMk (h.law.measurable.comp
      (measurable_fst.snd.prodMk measurable_snd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable (N : Nets)

theorem measurable_side_point (b : Bool) :
    Measurable (fun p : Sample × Site => N.point p.1 (b,p.2)) := by
  have hs : Measurable (fun ω => side ω b) := by cases b <;> unfold side <;> simp <;> fun_prop
  have hv : Measurable (fun p : Sample × Site => (side p.1 b).1.1 + embed p.2) :=
    (hs.comp measurable_fst).fst.fst.add ((measurable_of_countable _).comp measurable_snd)
  exact (Grid.continuous_turn.measurable.comp
    (measurable_fst.fst.prodMk hv)).const_smul (N.length b / N.k)

theorem measurable_single (b : Bool) (u : Site) :
    MeasurableSet (hits (fun ω => N.single ω u b)) := by
  have he : hits (fun ω => N.single ω u b) =
      (fun p : Sample × Site => nearest (N.point p.1 (b,p.2))) ⁻¹' {u} := by
    ext p
    exact (N.wide_frame p.1.1 b).mem_labels
  rw [he]
  exact (measurable_nearest.comp (N.measurable_side_point b)) (measurableSet_singleton u)

theorem measurable_selection (b : Bool) (u : Site) :
    MeasurableSet (hits (fun ω => (N.labels ω u).filter fun i => i.1 = b)) := by
  have he : hits (fun ω => (N.labels ω u).filter fun i => i.1 = b) =
      (fun p : Sample × Label => p.2.1) ⁻¹' {b} ∩
        (fun p : Sample × Label => (p.1,p.2.2)) ⁻¹' hits (fun ω => N.single ω u b) := by
    ext p
    rcases p with ⟨ω,c,i⟩
    change (c,i) ∈ (N.labels ω u).filter (fun i => i.1 = b) ↔ c = b ∧ i ∈ N.single ω u b
    rw [N.select_labels, Finset.mem_map]
    change (∃ j ∈ N.single ω u b, (b,j) = (c,i)) ↔ _
    constructor
    · rintro ⟨j,hj,hji⟩
      cases hji
      exact ⟨rfl,hj⟩
    · rintro ⟨rfl,hi⟩
      exact ⟨_,hi,rfl⟩
  rw [he]
  exact (measurable_snd.fst (measurableSet_singleton b)).inter
    ((measurable_fst.prodMk measurable_snd.snd) (N.measurable_single b u))

theorem measurable_record (b : Bool) : Measurable (N.record b) := by
  have hs : Measurable (fun ω => side ω b) := by cases b <;> unfold side <;> simp <;> fun_prop
  have hm : Measurable (fun p : Sample × Label =>
      Height.record N.k N.D (N.frame p.1.1 b) (side p.1 b,p.2.2)) := by
    have h : Measurable (fun p : Sample × Label => side p.1 b) := hs.comp measurable_fst
    exact (((N.measurable_side_point b).comp
      (measurable_fst.prodMk measurable_snd.snd)).prodMk
        ((Height.measurable_shift N.k N.D).comp
          (measurable_snd.snd.prodMk h.fst.snd))).prodMk
          (Height.measurable_recenter.comp (measurable_snd.snd.prodMk h.snd))
  cases b
  · exact measurable_fst.fst.prodMk (hm.prodMk measurable_fst.snd.snd)
  · exact measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
