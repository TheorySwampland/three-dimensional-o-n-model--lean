module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Count

/-! Restricting one side to all the parts of a partition. The resulting family still
records all of the positions on that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

/-- View a designated endpoint in a part as an endpoint in the entire configuration. -/
def includePart (π : Finpartition D) (A : Finset ι) (P : ↥π.parts) :
    ↥(cutTo A P.1) → ↥(cutTo A D) :=
  fun j => ⟨⟨j.1.1,π.subset P.2 j.1.2⟩,mem_coarse.2 ((mem_coarse (a := j.1)).1 j.2)⟩

/-- Restriction of one side to the selected endpoints of one part. -/
def piece (π : Finpartition D) (A : Finset ι) (x : ↥(cutTo A D) → Site) (P : ↥π.parts) :
    ↥(cutTo A P.1) → Site := x ∘ includePart π A P

theorem piece_injective (π : Finpartition D) (A : Finset ι) : Function.Injective (piece π A) := by
  intro x y h
  funext i
  obtain ⟨P,hP,hi⟩ := π.exists_mem i.1.2
  exact congrFun (congrFun h ⟨P,hP⟩) ⟨⟨i.1.1,hi⟩,mem_coarse.2 ((mem_coarse (a := i.1)).1 i.2)⟩

theorem includePart_coarse (π : Finpartition D) (A C : Finset ι) (P : ↥π.parts)
    (j : ↥(cutTo A P.1)) :
    includePart π A P j ∈ cutTo (cutTo C D) (cutTo A D) ↔ j ∈ cutTo (cutTo C P.1) (cutTo A P.1) := by
  simp only [mem_coarse]
  rfl

/-- Index the fibers by the remaining fine coordinates. -/
def key (C : Finset ι) (x : ι → Site) : ι → Site := fun i => if i ∈ C then 0 else x i

theorem key_fixed (C : Finset ι) (X : Finset (ι → Site)) : Fixed X (key C) C := by
  intro x _ y _ h i hi
  simpa only [key, ite_eq_right hi] using congrFun h i

theorem piece_fixed {Y : Type} {X : Finset (↥(cutTo A D) → Site)} {p : (↥(cutTo A D) → Site) → Y}
    (h : Fixed X p (cutTo (cutTo C D) (cutTo A D))) (π : Finpartition D)
    {x y : ↥(cutTo A D) → Site} (hx : x ∈ X) (hy : y ∈ X) (he : p x = p y) (P : ↥π.parts) :
    key (cutTo (cutTo C P.1) (cutTo A P.1)) (piece π A x P) =
      key (cutTo (cutTo C P.1) (cutTo A P.1)) (piece π A y P) := by
  funext i
  unfold key
  split
  · rfl
  · exact h x hx y hy he _ (mt (includePart_coarse π A C P i).1 ‹_›)

/-- Restriction of all positions on the designated side. -/
def side (D A : Finset ι) (x : ι → Site) : ↥(cutTo A D) → Site := fun i => x i.1

theorem piece_side (π : Finpartition D) (A : Finset ι) (x : ι → Site) (P : ↥π.parts) :
    piece π A (side D A x) P = side P.1 A x := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
