module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Two
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion

/-! Out of the four oriented overlap terms, exactly the two with
opposite orientations can use two bare direct edges. The common-angle
test admits such a pairing in both orientations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
  {v a b : I → ℝ} {hv : 0 ≤ v} {r : ℝ}
  {P N : List (Bool × I)} {S : Set I} {i j : I}

private theorem parallel (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S) (c : Bool) :
    physical g v ((c,i)::(c,j)::P) ((!c,i)::(!c,j)::N) ≤
      budget g v a b P N * (response g 1 i j + r ^ 2) * r ^ 2 := by
  have hn : c ≠ !c := by cases c <;> decide
  refine le_trans ?_ (fourth h i j)
  exact h.two_zero (i := (c,i)) (j := (!c,i)) (k := (c,j)) (l := (!c,j)) hi hi hj hj
    (cross_layer h hi hi hn) (cross_layer h hj hj hn)
    (cross_layer h hi hj hn) (cross_layer h hj hi hn)

private theorem opposite (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S) (c : Bool) :
    physical g v ((c,i)::(!c,j)::P) ((!c,i)::(c,j)::N) ≤
      response g 1 i j ^ 2 * physical g v P N +
        budget g v a b P N * (response g 1 i j + r ^ 2) * r ^ 2 := by
  have hn : c ≠ !c := by cases c <;> decide
  rw [physical_perm g hv (List.Perm.refl _) (List.Perm.swap _ _ _)]
  refine h.two hi hj hj hi (response_nonneg g 1 i j) (same_layer h hi hj c) ?_
    (cross_layer h hi hi hn) (cross_layer h hj hj hn.symm)
  rw [response_comm g 1 i j]
  exact same_layer h hj hi (!c)

theorem overlap_le (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S) :
    overlapPair g v P N i j ≤ response g 1 i j ^ 2 * physical g v P N / 2 +
      budget g v a b P N * (response g 1 i j + r ^ 2) * r ^ 2 := by
  rw [overlapPair, insert_pair]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false]
  have h₁ := parallel h hi hj true
  have h₂ := opposite h hi hj true
  have h₃ := opposite h hi hj false
  have h₄ := parallel h hi hj false
  simp only [Bool.not_true, Bool.not_false] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

private theorem aligned (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S) :
    physical g v ((true,i)::(false,i)::P) ((true,j)::(false,j)::N) ≤
      response g 1 i j ^ 2 * physical g v P N +
        budget g v a b P N * (response g 1 i j + r ^ 2) * r ^ 2 :=
  h.two hi hj hi hj (response_nonneg g 1 i j)
    (same_layer h hi hj true) (same_layer h hi hj false)
    (cross_layer h hi hj (by decide)) (cross_layer h hi hj (by decide))

theorem common_le (h : Frame g v hv a b r P N S) (hi : i ∈ S) (hj : j ∈ S) :
    common g v P N i j ≤ response g 1 i j ^ 2 * physical g v P N +
      budget g v a b P N * (response g 1 i j + r ^ 2) * r ^ 2 := by
  rw [common, insert_word]
  simp only [List.cons_append, List.nil_append]
  have hrev := aligned h hj hi
  rw [response_comm g 1 j i] at hrev
  linarith only [aligned h hi hj, hrev]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair
