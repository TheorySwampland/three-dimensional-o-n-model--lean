module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Disclosure

/-! Encode each disclosure by the class of the realized reading.
The finite indices run in chronological order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable {b : X → A} {l : List (Stage X)}

def atIndex (l : List (Stage X)) (i : Fin l.length) := l.get i.rev

def grade (l : List (Stage X)) (i : Fin l.length) (x : X) : Set X :=
  {z | (atIndex l i).read z x}

theorem grade_eq {x y : X} {i : Fin l.length} :
    grade l i x = grade l i y ↔ (atIndex l i).read x y := by
  have he := (atIndex l i).now
  refine ⟨fun h => ?_,fun h => ?_⟩
  · change x ∈ grade l i y
    rw [← h]
    exact he.refl _
  exact Set.ext fun _ => ⟨fun hz => he.trans hz h,fun hz => he.trans hz (he.symm h)⟩

theorem Disclosure.recover (h : Disclosure b l) {x y : X} (he : b x = b y)
    (hg : ∀ i, grade l i x = grade l i y) : x = y := by
  refine h.full x y ⟨he,fun s hs => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  simpa only [atIndex,Fin.rev_rev] using grade_eq.mp (hg i.rev)

private theorem later (h : Ordered b l) (x y : X) (i : Fin l.length) :
    (l.get i).before x y ↔ b x = b y ∧ ∀ j : Fin l.length, i < j → (l.get j).read x y := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons s l ih =>
    rw [Ordered] at h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (h.1 x y).trans ?_
      apply and_congr_right
      intro _
      constructor
      · intro ht j
        refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun k _ => ?_) j
        exact ht (l.get k) (List.get_mem ..)
      · intro ht t hmem
        obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hmem
        exact ht k.succ (Fin.succ_pos _)
    · refine (ih h.2 i).trans ?_
      apply and_congr_right
      intro _
      constructor
      · intro ht j
        refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun k h => ?_) j
        exact ht k (Fin.succ_lt_succ_iff.mp h)
      · intro ht j hj
        exact ht j.succ (Fin.succ_lt_succ_iff.mpr hj)

theorem before_iff (h : Ordered b l) (x y : X) (i : Fin l.length) :
    (atIndex l i).before x y ↔ b x = b y ∧ ∀ j < i, grade l j x = grade l j y := by
  refine (later h x y i.rev).trans (and_congr_right fun _ => ?_)
  constructor
  · intro ht j hj
    exact grade_eq.mpr (ht _ (Fin.rev_lt_rev.mpr hj))
  · intro ht j hj
    have h' := grade_eq.mp (ht j.rev (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr hj))
    simpa only [atIndex,Fin.rev_rev] using h'

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
