module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Cancel

/-! Keep the full derivative of a translated time step before passing
to the quotient. The constant identity cancels on the two sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {w : ι → ℝ}

theorem bounded_constant (L : F) : BoundedCoeff l
    (fun _ : ι => constFormalMultilinearSeries ℝ E L) := by
  intro n
  refine IsBigO.of_bound ‖constFormalMultilinearSeries ℝ E L n‖ ?_
  exact Eventually.of_forall fun _ => by rw [norm_one, mul_one]

theorem bounded_identity : BoundedCoeff l (identity ι E F) :=
  bounded_constant _

theorem IsIdentity.after {p : Family ι E (F →L[ℝ] F)} (h : IsIdentity l p)
    (q : Family ι E (G →L[ℝ] F)) : Close l w (p ⋄ q) q := by
  refine Close.of_eventually ?_
  filter_upwards [h] with s hs n x
  rw [chain, diag, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n)),
    hs, Nat.sub_zero, identity]
  · rfl
  intro i _ he
  rw [hs, identity, constFormalMultilinearSeries_apply_of_ne_zero he,
    zero_apply, map_zero, zero_apply]

theorem identity_ok : IsIdentity l (identity ι E F) :=
  Eventually.of_forall fun _ _ _ => rfl

theorem add_left (p q : Family ι E (G →L[ℝ] H)) (r : Family ι E (F →L[ℝ] G)) :
    Close l w ((p+q) ⋄ r) (p ⋄ r + q ⋄ r) := by
  refine Close.of_diag fun t n x => ?_
  simp only [chain, Pi.add_apply, FormalMultilinearSeries.add_apply, _root_.add_apply,
    diag, map_add, sum_add_distrib]

theorem add_right (p : Family ι E (G →L[ℝ] H)) (q r : Family ι E (F →L[ℝ] G)) :
    Close l w (p ⋄ (q+r)) (p ⋄ q + p ⋄ r) := by
  refine Close.of_diag fun t n x => ?_
  simp only [chain, Pi.add_apply, FormalMultilinearSeries.add_apply, _root_.add_apply,
    diag, map_add, sum_add_distrib]

variable {f : Family ι E X} {A : Family ι E (G →L[ℝ] G)}
    {B : Family ι E (F →L[ℝ] F)} {J K : Family ι E (F →L[ℝ] G)}

theorem Modulo.remove_identity
    (h : Modulo l w f ((identity ι E G + A) ⋄ J) (J ⋄ (identity ι E F + B))) :
    Modulo l w f (A ⋄ J) (J ⋄ B) := by
  have h₁ : Close l w ((identity ι E G + A) ⋄ J) (J + A ⋄ J) :=
    (add_left _ _ _).trans ((identity_ok.after J).add (Close.refl _))
  have h₂ : Close l w (J ⋄ (identity ι E F + B)) (J + J ⋄ B) :=
    (add_right _ _ _).trans ((identity_ok.before J).add (Close.refl _))
  have he := (h₁.symm.modulo f).trans (h.trans (h₂.modulo f))
  simpa only [add_sub_cancel_left] using he.sub (Modulo.refl f J)

theorem Modulo.step
    (h : Modulo l w f ((identity ι E G + A) ⋄ J) (K ⋄ (identity ι E F + B)))
    (hk : Modulo l w f K J) (hb : BoundedCoeff l B) : Modulo l w f (A ⋄ J) (J ⋄ B) :=
  (h.trans (hk.before (bounded_add bounded_identity hb))).remove_identity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
