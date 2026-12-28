module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Measurable

/-! The active set and its earlier marks are measurable random finite
sets. The numbers of rows and columns need not be fixed in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

private theorem varying {S : Sample → Finset Label} {F : Finset Label → Sample → Observable}
    (hs : ∀ j, MeasurableSet {ω | j ∈ S ω})
    (hf : ∀ A, Measurable (fun z : Sample × SpinConfiguration 2 => F A z.1 z.2)) :
    Measurable (fun z : Sample × SpinConfiguration 2 => F (S z.1) z.1 z.2) := by
  have hm : Measurable S :=
    measurable_finset_iff.mpr fun j => measurableSet_setOfPred.mp (hs j)
  have hu : Measurable (fun p : Finset Label × (Sample × SpinConfiguration 2) =>
      F p.1 p.2.1 p.2.2) := measurable_from_prod_countable_right hf
  exact hu.comp ((hm.comp measurable_fst).prodMk measurable_id)

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (p : Part) (b : Bool)

theorem measurable_active (i j : Label) :
    MeasurableSet {ω | j ∈ ((N.overlay W ν p).update b).active ω i} := by
  change MeasurableSet {ω | j ∈ (N.cut ω i).filter fun k => k.1 = b}
  simp only [Finset.mem_filter,Set.ofPred_and]
  exact (N.measurableSet_cut i j).inter (MeasurableSet.const _)

theorem measurable_update (i : Label) (A : Finset Label) :
    Measurable (fun z : Sample × SpinConfiguration 2 =>
      ((N.overlay W ν p).update b).read z.1 i A z.2) := by
  refine varying (S := fun ω => ((N.overlay W ν p).update (!b)).active ω i ∪ A)
    (F := fun S ω => N.read W ν p ω i S) ?_ (N.measurable_read W ν p i)
  intro j
  simp only [Finset.mem_union,Set.ofPred_or]
  exact (N.measurable_active W ν p (!b) i j).union (MeasurableSet.const _)

theorem measurable_change (i k : Label) :
    Measurable (fun z : Sample × SpinConfiguration 2 =>
      ((N.overlay W ν p).update b).stage.change z.1 i k z.2) := by
  let U := (N.overlay W ν p).update b
  let S := fun ω => earlier (U.active ω i) (U.rank ω) k
  have hs (j : Label) : MeasurableSet {ω | j ∈ S ω} := by
    simp only [S,earlier,Finset.mem_filter,Set.ofPred_and]
    exact (N.measurable_active W ν p b i j).inter
      (measurableSet_lt (measurable_priority j) (measurable_priority k))
  have hf (A : Finset Label) : Measurable
      (fun z : Sample × SpinConfiguration 2 => U.read z.1 i A z.2) :=
    N.measurable_update W ν p b i A
  have h₁ := varying (F := fun A ω => U.read ω i (insert k A)) hs (fun A => hf _)
  have h₂ := varying (F := fun A ω => U.read ω i A) hs hf
  simp only [Update.stage,ite_apply,increment,Pi.sub_apply,Pi.zero_apply]
  exact Measurable.ite (measurable_fst (N.measurable_active W ν p b i k)) (h₁.sub h₂) measurable_const

theorem measurable_changes (u : Site) :
    Measurable (fun z : Sample × SpinConfiguration 2 => N.changes W ν p b z.1 u z.2) := by
  let U := (N.overlay W ν p).update b
  refine varying (S := fun ω => U.marks ω 0)
    (F := fun B ω => ∑ k ∈ B, ∑ i ∈ U.roots ω (-u), U.stage.change ω i k) ?_ ?_
  · intro i
    change MeasurableSet {ω | i ∈ (N.labels ω 0).filter fun j => j.1 = b}
    simp only [Finset.mem_filter,Set.ofPred_and,N.mem_labels]
    exact (measurableSet_eq_fun (N.measurable_anchor i) measurable_const).inter (MeasurableSet.const _)
  · intro B
    simp only [Finset.sum_apply]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have hh : ∀ i, MeasurableSet {ω | i ∈ N.labels ω (-u)} := by
      intro i
      simp only [N.mem_labels]
      exact measurableSet_eq_fun (N.measurable_anchor i) measurable_const
    refine varying (F := fun A ω σ => ∑ i ∈ A, U.stage.change ω i k σ) hh ?_
    intro A
    exact Finset.measurable_fun_sum _ fun i _ => N.measurable_change W ν p b i k

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
