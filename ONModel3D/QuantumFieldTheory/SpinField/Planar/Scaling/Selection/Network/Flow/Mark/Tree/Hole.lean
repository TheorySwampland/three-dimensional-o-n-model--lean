module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Graft
import Mathlib.Tactic.Linarith

/-! A protected family strictly inside the unit ball may be inserted whenever every outer item either avoids that ball or surrounds it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

def Near (A B : ℝ) (i : Item) : Prop := radius i.center + A * i.last B < 1

def Surround (A : ℝ) (i : Item) : Prop := radius i.center + 1 < i.hole A

def Clear (A B : ℝ) (i : Item) : Prop :=
  1 + A * i.last B < radius i.center ∨ Surround A i

theorem avoid (hi : 1 + A * i.last B < radius i.center) (hj : Near A B j) : Apart A B i j := by
  have he := dist_triangle (Volume.center i.center) (Volume.center j.center) (Volume.center 0)
  simp only [Volume.dist_center,sub_zero] at he
  unfold Near at hj
  unfold Apart
  linarith only [hi,hj,he]

theorem surround (hi : Surround A i) (hj : Near A B j) : Within A B j i := by
  have he := dist_triangle (Volume.center j.center) (Volume.center 0) (Volume.center i.center)
  simp only [Volume.dist_center,sub_zero,radius_flip 0 i.center] at he
  unfold Surround at hi
  unfold Near at hj
  unfold Within
  linarith only [hi,hj,he]

theorem Clear.free (hi : Clear A B i) (hj : Near A B j) : Free A B i j := by
  rcases hi with hi|hi
  · exact Or.inl (avoid hi hj)
  exact Or.inr (Or.inr (surround hi hj))

theorem exclusion (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : Apart A B i j) :
    ¬Within A B i j := by
  intro hh
  have hp := mul_pos (zero_lt_one.trans_le hA) (i.last_pos hB)
  unfold Apart at ha
  unfold Within at hh
  linarith only [ha,hh,hole_bound hA hB j,hp]

theorem opening (hA : 1 ≤ A) (hB : 1 ≤ B) (hs : ∀ i ∈ s, Clear A B i)
    (ht : ∀ j ∈ t, Near A B j) : Insertion A B s t (Surround A) := by
  constructor
  · exact disjoint_left.mpr fun i hi hj => free_irrefl hA hB i ((hs i hi).free (ht i hj))
  · intro i hi j hj
    rcases hs i hi with hi|hi
    · exact exclusion hA hB (avoid hi (ht j hj))
    intro hij
    exact (smaller hA hB (surround hi (ht j hj))).not_ge (smaller hA hB hij).le
  intro i hi j hj
  refine ⟨fun h => ?_,fun hc => surround hc (ht j hj)⟩
  exact (hs i hi).resolve_left fun ha => exclusion hA hB (i := j) (j := i)
    (by rw [Apart,add_comm,radius_flip]; exact avoid ha (ht j hj)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
