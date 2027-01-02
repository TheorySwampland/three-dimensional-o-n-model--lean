module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Template

/-! A wall is a linear combination of the same direct and reflected words
as the endpoint chart. Canonical support order is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Network Diagram WordJet PowerSeries Finset
open Network.Flow (Pattern)
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Matrix

variable {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    {κ : Type} [Fintype κ] [DecidableEq κ] {b : Book κ}

theorem inside (b : Book κ) (f : ReadingAt s) (i : Chain s) (j : ℕ) (k : κ) :
    value b f (((b.scheme s).wall i j).inside k) = evaluate (front b i j) (b.left k) := by
  rw [Book.scheme,Cut.scheme,template,evaluate_apply,← sum_coe_sort (b.left k).support]
  refine Finset.sum_congr (M := AlgebraAt s) rfl fun w _ => ?_
  have h : b.inner k w.val = b.left k w.val *
      (Flow.Pattern.direct w.val).stripUnit b.base b.unit := rfl
  rw [h,map_mul,mul_smul]
  rfl

theorem outside (b : Book κ) (f : ReadingAt s) (i : Chain s) (j : ℕ) (k : κ) :
    value b f (((b.scheme s).wall i j).outside k) = evaluate (rear b i j) (b.right k) := by
  rw [Book.scheme,Cut.scheme,template,evaluate_apply,← sum_coe_sort (b.right k).support]
  refine Finset.sum_congr (M := AlgebraAt s) rfl fun w _ => ?_
  rw [Book.right_unit,map_mul,mul_smul]
  rfl

structure Rotation (b : Book κ) (a : Group3) (T : Matrix κ κ ℝ) : Prop where
  orthogonal : T * Tᵀ = 1
  inner : ∀ k, Eliminate.turnList a (b.left k) = ∑ i, T i k • b.left i
  outer : ∀ k, Eliminate.turnList a (b.right k) = ∑ i, T i k • b.right i

namespace Rotation

variable {T : Matrix κ κ ℝ} (h : Rotation b a T) (p : Motion a x y)

include h

theorem valid : T.map C * (T.map C)ᵀ = 1 := by
  change T.map C * ((Tᵀ).map C) = 1
  rw [← Matrix.map_mul,h.orthogonal]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem front_value (f : ReadingAt s) (g : ReadingAt s') (i : Chain s) (j : ℕ) (k : κ) :
    carry p (value b f (((b.scheme s).wall i j).inside k)) =
      ∑ l, T.map C l k • value b g (((b.scheme s').wall (p.ring i) j).inside l) := by
  simp only [inside,Matrix.map_apply]
  exact evaluate_rotation (front b i j) (front b (p.ring i) j)
    (carry p).toLinearMap (carry_front p b i j) T b.left k (h.inner k)

theorem rear_value (f : ReadingAt s) (g : ReadingAt s') (i : Chain s) (j : ℕ) (k : κ) :
    carry p (value b f (((b.scheme s).wall i j).outside k)) =
      ∑ l, T.map C l k • value b g (((b.scheme s').wall (p.ring i) j).outside l) := by
  simp only [outside,Matrix.map_apply]
  exact evaluate_rotation (rear b i j) (rear b (p.ring i) j)
    (carry p).toLinearMap (carry_rear p b i j) T b.right k (h.outer k)

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
