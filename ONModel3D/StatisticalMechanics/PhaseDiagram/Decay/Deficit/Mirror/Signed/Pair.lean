module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Batch

/-! A common close pair is resolved identically for every displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

/-- A close pair disjoint from the retained labels and close at every actual placement. -/
structure Batch.Pair (S : Batch ι Ω 𝒰 μ) (j : ℕ) (s : State ι)
    (C : Finset (Option ι)) (f g : ι) : Prop where
  left : f ∉ S.retain
  right : g ∉ S.retain
  close : ∀ u, Close (S.frame u) j s C f g

theorem Batch.Pair.split_eq (hp : S.Pair j s C f g) (u : 𝒰) (D : Dress ι Ω Unit) :
    S.insertAt u (S.base.splitDress j s D f g) =
      (S.actual u).splitDress j s (S.insertAt u D) f g := by
  rw [Tower.splitDress, S.insertAt_set u hp.right, S.insertAt_set u hp.left, Tower.splitDress,
    S.cut u hp.left, S.cut u hp.right]
  rfl

theorem Batch.Pair.merge_eq (hp : S.Pair j s C f g) (u : 𝒰) (D : Dress ι Ω Unit) :
    S.insertAt u (S.base.mergeDress j s D f g) =
      (S.actual u).mergeDress j s (S.insertAt u D) f g := by
  rw [Tower.mergeDress, S.insertAt_set u hp.right, Tower.mergeDress, S.cut u hp.left,
    S.cut u hp.right]
  rfl

theorem Batch.Pair.last_eq (hp : S.Pair j s C f g) (u : 𝒰) (D : Dress ι Ω Unit) :
    S.insertAt u (S.base.lastDress j s D f g) =
      (S.actual u).lastDress j s (S.insertAt u D) f g := by
  rw [Tower.lastDress, Tower.lastDress, S.cut u hp.left, S.cut u hp.right]
  rfl

variable [Fintype ι] [IsProbabilityMeasure μ]

theorem Batch.Valid.split (V : S.Valid A j 2 2 s D) (h : S.Good) (hj : j ≤ S.base.last)
    (hp : S.Pair j s C f g) {U : Finset (Option ι)} (hU : U ∈ State.parts C f g) :
    S.Valid A j 2 2 (s.split j C f g U) (S.base.splitDress j s D f g) := by
  intro u
  rw [hp.split_eq]
  exact (V u).split (h u) hj (hp.close u) (notMem_empty _) (notMem_empty _) hU

theorem Batch.Valid.merge (V : S.Valid A j 2 2 s D) (h : S.Good) (hj : j ≤ S.base.last)
    (hp : S.Pair j s C f g) (hc : State.rest C f g ≠ ∅) :
    S.Valid A j 2 2 (s.merge j C f) (S.base.mergeDress j s D f g) := by
  intro u
  rw [hp.merge_eq]
  exact (V u).merge (h u) hj (hp.close u) (notMem_empty _) (notMem_empty _) hc

theorem Batch.Valid.last (V : S.Valid A j 2 2 s D) (h : S.Good) (hj : j ≤ S.base.last)
    (hp : S.Pair j s C f g) (hc : State.rest C f g = ∅) :
    S.Valid A j 2 2 (s.last j C) (S.base.lastDress j s D f g) := by
  intro u
  rw [hp.last_eq]
  exact (V u).last (h u) hj (hp.close u) (notMem_empty _) (notMem_empty _) hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
