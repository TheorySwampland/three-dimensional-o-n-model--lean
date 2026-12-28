module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Assoc

/-! The bounded ideal of a moving vector is stable under bilinear
operations with bounded factors. The vector generating the ideal may
itself be replaced by a bounded multiple of a second vector. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G H X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {w : ι → ℝ}

def Modulo (l : Filter ι) (w : ι → ℝ) (f : Family ι E X) (p q : Family ι E F) : Prop :=
  ∃ A : Family ι E (X →L[ℝ] F), BoundedCoeff l A ∧ Close l w (p-q) (apply A f)

variable {p q r s : Family ι E F} {f : Family ι E X} {g : Family ι E Y}

theorem bounded_add (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) : BoundedCoeff l (p+q) :=
  fun i => (hp i).add (hq i)

theorem bounded_sub (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) : BoundedCoeff l (p-q) :=
  fun i => (hp i).sub (hq i)

theorem Close.add (h : Close l w p q) (h' : Close l w r s) : Close l w (p+r) (q+s) := by
  intro n N
  refine ((h n N).add (h' n N)).congr_left fun z => ?_
  simp only [Pi.add_apply, FormalMultilinearSeries.add_apply, _root_.add_apply]
  abel

theorem Close.sub (h : Close l w p q) (h' : Close l w r s) : Close l w (p-r) (q-s) := by
  intro n N
  refine ((h n N).sub (h' n N)).congr_left fun z => ?_
  simp only [Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply]
  abel

theorem Close.modulo (h : Close l w p q) (f : Family ι E X) : Modulo l w f p q := by
  refine ⟨0, fun i => ?_, ?_⟩
  · exact IsBigO.of_bound 0 (Eventually.of_forall fun s => by simp)
  intro n N
  refine (h n N).congr_left fun z => ?_
  simp only [Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    apply, diag, Pi.zero_apply, FormalMultilinearSeries.zero_apply, _root_.zero_apply,
    ContinuousLinearMap.id_apply, sum_const_zero, sub_zero]

namespace Modulo

theorem iff_multiple (hw : ∀ᶠ t in l, 0 ≤ w t) :
    Modulo l w f p q ↔ Multiple l w (p-q) f := by
  simp only [Modulo, factor_iff, factor_iff_close hw]

theorem refl (f : Family ι E X) (p : Family ι E F) : Modulo l w f p p :=
  (Close.refl p).modulo f

theorem add (h : Modulo l w f p q) (h' : Modulo l w f r s) :
    Modulo l w f (p+r) (q+s) := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨B, hB, he'⟩ := h'
  refine ⟨A+B, bounded_add hA hB, ?_⟩
  rw [add_sub_add_comm]
  exact (he.add he').trans (apply_add _ _ _)

theorem sub (h : Modulo l w f p q) (h' : Modulo l w f r s) :
    Modulo l w f (p-r) (q-s) := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨B, hB, he'⟩ := h'
  refine ⟨A-B, bounded_sub hA hB, ?_⟩
  rw [show p-r-(q-s) = p-q-(r-s) by abel]
  exact (he.sub he').trans (apply_sub _ _ _)

theorem symm (h : Modulo l w f p q) : Modulo l w f q p := by
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using
    (refl f (p+q)).sub h

theorem trans (h : Modulo l w f p q) (h' : Modulo l w f q r) : Modulo l w f p r := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨B, hB, he'⟩ := h'
  refine ⟨A+B, bounded_add hA hB, ?_⟩
  rw [← sub_add_sub_cancel p q r]
  exact (he.add he').trans (apply_add _ _ _)

theorem right (h : Modulo l w f p q) (B : G →L[ℝ] F →L[ℝ] H) {u : Family ι E G}
    (hu : BoundedCoeff l u) : Modulo l w f (product B u p) (product B u q) := by
  obtain ⟨A, hA, he⟩ := h
  let L := (ContinuousLinearMap.compL ℝ X F H).comp B
  refine ⟨product L u A, bounded L hu hA, (right_diff B u p q).trans
    ((he.right B hu).trans ?_)⟩
  exact (assoc L (ContinuousLinearMap.id ℝ (X →L[ℝ] H))
    (ContinuousLinearMap.id ℝ (X →L[ℝ] F)) B (fun _ _ _ => rfl) u A f).symm

theorem left (h : Modulo l w f p q) (B : F →L[ℝ] G →L[ℝ] H) {u : Family ι E G}
    (hu : BoundedCoeff l u) : Modulo l w f (product B p u) (product B q u) :=
  ((flip B p u).modulo f).trans ((h.right B.flip hu).trans ((flip B q u).symm.modulo f))

theorem replace (h : Modulo l w f p q) (hs : Modulo l w g f 0) : Modulo l w g p q := by
  obtain ⟨A, hA, he⟩ := h
  have hx := hs.right (ContinuousLinearMap.id ℝ (X →L[ℝ] F)) hA
  have hz : Close l w (apply A (0 : Family ι E X)) 0 := by
    refine Close.of_diag fun t n x => ?_
    simp [apply, diag]
  have hi : Modulo l w g (p-q) 0 := (he.modulo g).trans (hx.trans (hz.modulo g))
  rwa [Modulo, sub_zero] at hi

end Modulo
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
