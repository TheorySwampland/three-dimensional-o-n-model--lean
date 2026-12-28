module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Close
import Mathlib.Algebra.BigOperators.Intervals

/-! The quotient of the moving coefficients only uses diagonal values.
Products of compatible bilinear maps associate there, because both
sides are sums on the same finite triangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G H X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : Filter ι} {w : ι → ℝ}

theorem flip (B : F →L[ℝ] G →L[ℝ] H) (p : Family ι E F) (q : Family ι E G) :
    Close l w (product B p q) (product B.flip q p) := by
  refine Close.of_diag fun t n x => ?_
  rw [diag, diag, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
  rfl

theorem assoc (L : F →L[ℝ] G →L[ℝ] X) (M : X →L[ℝ] H →L[ℝ] Z)
    (R : G →L[ℝ] H →L[ℝ] Y) (N : F →L[ℝ] Y →L[ℝ] Z)
    (he : ∀ f g h, M (L f g) h = N f (R g h))
    (p : Family ι E F) (q : Family ι E G) (r : Family ι E H) :
    Close l w (product M (product L p q) r) (product N p (product R q r)) := by
  refine Close.of_diag fun t n x => ?_
  let u (i j : ℕ) := N (p t i fun _ => x) (R (q t j fun _ => x) (r t (n-i-j) fun _ => x))
  rw [diag, diag]
  refine Eq.trans ?_ ((sum_range_diag_flip (n+1) u).trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [diag, map_sum, sum_apply]
    refine sum_congr rfl fun j hj => ?_
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    unfold u
    rw [he, show n - j - (i-j) = n-i by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [diag, map_sum, show n+1-i = n-i+1 by omega]

theorem left_diff (B : F →L[ℝ] G →L[ℝ] H) (p q : Family ι E F) (r : Family ι E G) :
    Close l w (product B p r - product B q r) (product B (p-q) r) := by
  refine Close.of_diag fun t n x => ?_
  simp only [Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    diag, map_sub, sum_sub_distrib]

theorem right_diff (B : F →L[ℝ] G →L[ℝ] H) (p : Family ι E F) (q r : Family ι E G) :
    Close l w (product B p q - product B p r) (product B p (q-r)) := by
  refine Close.of_diag fun t n x => ?_
  simp only [Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    diag, map_sub, sum_sub_distrib]

theorem apply_add (p q : Family ι E (F →L[ℝ] G)) (r : Family ι E F) :
    Close l w (apply p r + apply q r) (apply (p+q) r) := by
  refine Close.of_diag fun t n x => ?_
  simp only [apply, Pi.add_apply, FormalMultilinearSeries.add_apply, _root_.add_apply,
    diag, ContinuousLinearMap.id_apply, sum_add_distrib]

theorem apply_sub (p q : Family ι E (F →L[ℝ] G)) (r : Family ι E F) :
    Close l w (apply p r - apply q r) (apply (p-q) r) :=
  left_diff _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
