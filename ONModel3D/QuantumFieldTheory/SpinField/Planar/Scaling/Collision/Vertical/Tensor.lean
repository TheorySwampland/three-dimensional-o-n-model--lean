module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Cauchy.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Entry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear.Word

/-! In a vertical insertion the two replicas use the same site. Moving
only its positive leg gives a difference on the gain side. Removing
the negative leg afterwards gives a quadratic form on the loss side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Cloud (Stage spot atom inner Same)
open Lower (wall direct)
open Replica.Free (Dose)
open List (replicate)
open Descent (entry)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem insert_core (o : Bool) (x : Dose) (i j : ℕ) (l : Site) :
    Same (Cloud.insertAt l o (core o x i j)) (pair o x (atom l) (atom l) i j) := by
  cases o
  · exact Cloud.insert_false l (replicate i x) [] (replicate j x) []
  · exact Cloud.insert_true l (replicate j x) [] (replicate i x) []

private theorem inner_pair (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (u v w : Dose) :
    inner ν z a.2 0 ((wall c).height a.2)
      (pair o (spot 0 a) u w i j) (pair o (spot 0 a) v w i j) =
      gain ν z c a j u v * loss ν z c a i w := by
  cases o <;> simp [pair, Cloud.inner_tensor hν, gain, loss, mul_comm]

theorem square_split_at (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (l : Site) :
    square ν z c a (splitDiff o (spot 0 a) i j l) =
      defect ν z c a j l * loss ν z c a i (atom l) := by
  have hs := (insert_core o (spot 0 a) i j l).sub
    (Same.refl (separate o (spot 0 a) (atom l) i j))
  rw [square, splitDiff, hs.inner_left, hs.inner_right, Cloud.inner_sub_self hν]
  simp only [separate, inner_pair hν z c a, defect]
  ring

theorem square_separate_at (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (v : Dose) (m : ℝ) :
    square ν z c a (separate o (spot 0 a) v i j - m • core o (spot 0 a) (i-1) (j+1)) =
      gain ν z c a j (spot 0 a) (spot 0 a) *
        (entry (direct ν z c a v) i 1 i 1 -
          2 * m * entry (direct ν z c a v) i 0 (i-1) 1 +
          m^2 * entry (direct ν z c a v) (i-1) 0 (i-1) 0) := by
  have he := Lower.one_comm hν z a.2 0 ((wall c).height a.2)
    (replicate i (spot 0 a)) [v] (replicate (i-1) (spot 0 a)) []
  rw [square, Cloud.inner_sub_self hν, Cloud.inner_smul_right, Cloud.inner_smul_left,
    Cloud.inner_smul_right]
  cases o <;> simp only [separate, pair, core, Cloud.power, Bool.false_eq_true, ↓reduceIte,
    Cloud.inner_tensor hν, gain, direct, Descent.entry_front hν,
    List.replicate_succ, List.replicate_zero, he] <;> ring

theorem square_split (h : Regular ν z Δ) (c : ℝ) (a : Stage) (o : Bool) (i j : ℕ) (l : Site) :
    square ν z c a (splitDiff o (spot 0 a) i j l) =
      defect ν z c a j l * loss ν z c a i (atom l) :=
  square_split_at h.free z c a o i j l

theorem square_separate (h : Regular ν z Δ) (c : ℝ) (a : Stage) (o : Bool)
    (i j : ℕ) (v : Dose) (m : ℝ) :
    square ν z c a (separate o (spot 0 a) v i j - m • core o (spot 0 a) (i-1) (j+1)) =
      gain ν z c a j (spot 0 a) (spot 0 a) *
        (entry (direct ν z c a v) i 1 i 1 -
          2 * m * entry (direct ν z c a v) i 0 (i-1) 1 +
          m^2 * entry (direct ν z c a v) (i-1) 0 (i-1) 0) :=
  square_separate_at h.free z c a o i j v m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
