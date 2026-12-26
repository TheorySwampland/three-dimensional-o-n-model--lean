module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

/-! A close pair never includes a label whose difference is still present.
The cut, split and merge of the other labels commute with every choice of offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant Function

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [DecidableEq ι] {W : Choice ι Ω μ} {H U : Finset ι} {l : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g : ι}

/-- A pair admissible in every term of the mixed difference. -/
structure Pair (W : Choice ι Ω μ) (H : Finset ι) (l : ℕ) (s : State ι)
    (C : Finset (Option ι)) (f g : ι) : Prop where
  left : f ∉ H
  right : g ∉ H
  close : ∀ U ⊆ H, Close (W.frame U) l s C f g

theorem Pair.pick_split (h : W.Pair H l s C f g) (hU : U ⊆ H) (D : Dress ι Ω Unit) :
    W.pick U (W.base.splitDress l s D f g) = (W.view U).splitDress l s (W.pick U D) f g := by
  have hf := notMem_mono hU h.left
  have hg := notMem_mono hU h.right
  rw [Tower.splitDress, W.pick_set _ hg, W.pick_set _ hf, Tower.splitDress, W.pick_cut hf,
    W.pick_cut hg]
  rfl

theorem Pair.pick_merge (h : W.Pair H l s C f g) (hU : U ⊆ H) (D : Dress ι Ω Unit) :
    W.pick U (W.base.mergeDress l s D f g) = (W.view U).mergeDress l s (W.pick U D) f g := by
  have hf := notMem_mono hU h.left
  have hg := notMem_mono hU h.right
  rw [Tower.mergeDress, W.pick_set _ hg, Tower.mergeDress, W.pick_cut hf, W.pick_cut hg]
  rfl

theorem Pair.pick_last (h : W.Pair H l s C f g) (hU : U ⊆ H) (D : Dress ι Ω Unit) :
    W.pick U (W.base.lastDress l s D f g) = (W.view U).lastDress l s (W.pick U D) f g := by
  have hf := notMem_mono hU h.left
  have hg := notMem_mono hU h.right
  rw [Tower.lastDress, Tower.lastDress, W.pick_cut hf, W.pick_cut hg]
  rfl

variable [Fintype ι] [IsProbabilityMeasure μ] {A : ℝ}

theorem Ready.split (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (hl : l ≤ W.base.last) (h : W.Pair H l s C f g)
    {T : Finset (Option ι)} (hT : T ∈ State.parts C f g) :
    W.Ready H A l 2 2 (s.split l C f g T) (W.base.splitDress l s D f g) := by
  refine ⟨fun U hU => ?_, fun i hi => ?_⟩
  · rw [h.pick_split hU]
    exact (V.valid _ hU).split (hg U) hl (h.close _ hU) (notMem_empty _) (notMem_empty _) hT
  · have hf : i ≠ f := ne_of_mem_of_not_mem hi h.left
    have hg' : i ≠ g := ne_of_mem_of_not_mem hi h.right
    simpa only [Tower.splitDress, Dress.set, update_of_ne hf, update_of_ne hg'] using V.single i hi

theorem Ready.merge (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (hl : l ≤ W.base.last) (h : W.Pair H l s C f g) (hC : State.rest C f g ≠ ∅) :
    W.Ready H A l 2 2 (s.merge l C f) (W.base.mergeDress l s D f g) := by
  refine ⟨fun U hU => ?_, fun i hi => ?_⟩
  · rw [h.pick_merge hU]
    exact (V.valid _ hU).merge (hg U) hl (h.close _ hU) (notMem_empty _) (notMem_empty _) hC
  · have hg' : i ≠ g := ne_of_mem_of_not_mem hi h.right
    simpa only [Tower.mergeDress, Dress.set, update_of_ne hg'] using V.single i hi

theorem Ready.last (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (hl : l ≤ W.base.last) (h : W.Pair H l s C f g) (hC : State.rest C f g = ∅) :
    W.Ready H A l 2 2 (s.last l C) (W.base.lastDress l s D f g) := by
  refine ⟨fun U hU => ?_, V.single⟩
  rw [h.pick_last hU]
  exact (V.valid _ hU).last (hg U) hl (h.close _ hU) (notMem_empty _) (notMem_empty _) hC

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
