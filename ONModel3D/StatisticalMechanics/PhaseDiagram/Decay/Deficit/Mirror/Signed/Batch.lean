module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Induct

/-! Simultaneous merging of arbitrary signed displacements. Retained labels have a variable physical position and a common filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The finite parameter may govern several translations at once. The frames agree on
all labels that can be merged in the common history. -/
structure Batch (ι Ω 𝒰 : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  base : Tower ι Ω μ
  frame : 𝒰 → Frame ι
  retain : Finset ι
  start : 𝒰 → ι → Ω → ℝ
  weight : 𝒰 → ℝ
  origin : 𝒰

namespace Batch

variable (S : Batch ι Ω 𝒰 μ) [DecidableEq ι]

/-- The frame at the physical positions of a given parameter. -/
def actual (u : 𝒰) : Tower ι Ω μ := { S.base with frame := S.frame u }

/-- Only the unaveraged readings of retained labels are substituted. -/
def insertAt (u : 𝒰) (D : Dress ι Ω Unit) : Dress ι Ω Unit :=
  { D with read := fun t i => if i ∈ S.retain then S.start u i else D.read t i }

def term (s : State ι) (D : Dress ι Ω Unit) (u : 𝒰) : ℝ :=
  value μ S.base.model.move S.base.extra (fun _ => 1) s.blocks (S.insertAt u D)

def total [Fintype 𝒰] (s : State ι) (D : Dress ι Ω Unit) : ℝ :=
  ∑ u, S.weight u * S.term s D u

/-- A common state with separate validity at every physical placement. -/
def Valid [Fintype ι] (A : ℝ) (j e e' : ℕ) (s : State ι) (D : Dress ι Ω Unit) : Prop :=
  ∀ u : 𝒰, (S.actual u).Valid ∅ (fun _ => S.start u) A j e e' s (S.insertAt u D)

def Good : Prop := ∀ u, (S.actual u).Good

end Batch

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

theorem Batch.insertAt_set (S : Batch ι Ω 𝒰 μ) (u : 𝒰) (hi : i ∉ S.retain)
    (D : Dress ι Ω Unit) (F : Unit → Ω → ℝ) (a : ℝ) (m : ℕ) :
    S.insertAt u (D.set i F a m) = (S.insertAt u D).set i F a m := by
  unfold insertAt Dress.set
  congr 1
  funext t k
  by_cases hk : k = i
  · subst k
    simp [hi]
  · simp [hk]

theorem Batch.cut (u : 𝒰) (hi : i ∉ S.retain) :
    (S.actual u).cutRead j s (S.insertAt u D) i = S.base.cutRead j s D i := by
  funext t
  simp only [Tower.cutRead, Tower.trim, actual, insertAt, ite_eq_right hi]

variable [Fintype ι]

theorem Batch.Valid.family (V : S.Valid A j e e' s D) : Family s.blocks :=
  (V S.origin).family

theorem Batch.Valid.card (V : S.Valid A j e e' s D) : ∑ C ∈ s.blocks, #C ≤ S.base.label :=
  (V S.origin).card_sum

theorem Batch.Valid.weaken (V : S.Valid A j e e' s D) {a b : ℕ} (ha : a ≤ e) (hb : b ≤ e') :
    S.Valid A j a b s D := fun u => (V u).weaken ha hb

theorem Batch.Valid.next (V : S.Valid A j 0 0 s D) (h : S.Good) :
    S.Valid A (j+1) 2 2 s D := fun u => (V u).next (h u)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
