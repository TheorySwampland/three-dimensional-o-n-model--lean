module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Contract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Picard iteration on nested time domains. All iterates remain in the
fixed ball and the next difference has geometric decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale

open Set MeasureTheory Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z : ∀ r, T r} {C R : ℝ} {J : Reserve A z C R}
    {u v : ℝ → E} {a r t : ℝ} {n : ℕ}

def iterate (A : Operator E T) (z : ∀ r, T r) (u : ℝ → E) (a : ℝ) :
    ℕ → ∀ r, ℝ → T r
  | 0 => fun r _ => z r
  | n+1 => step A z u (width a n) (iterate A z u a n)

structure Approx (J : Reserve A z C R) (u : ℝ → E) (a : ℝ) (n : ℕ) : Prop where
  piece : Piece J u (width a n) (iterate A z u a n)
  near : ∀ ⦃r t⦄, Window u (width a n) r t →
    ‖iterate A z u a n r t - z r‖ ≤ radius R n
  increment : ∀ ⦃r t⦄, Window u (width a n) r t →
    ‖iterate A z u a (n+1) r t - iterate A z u a n r t‖ * gap u (width a n) r t ≤
      budget R n * width a n * (1+r)

namespace Approx

theorem zero (J : Reserve A z C R) (hv : Travel v u) (hs : Small a C R) :
    Approx J u a 0 := by
  refine ⟨Piece.constant J hs.size.le _ _, ?_, fun _ _ hw => J.first hv hs hw⟩
  intro r t _
  simp [iterate, radius]

theorem next_near (h : Approx J u a n) (hs : Small a C R)
    (hw : Window u (width a (n+1)) r t) :
    ‖iterate A z u a (n+1) r t - z r‖ ≤ radius R (n+1) := by
  have hw' := hw.extend (hs.width_lt n).le
  have hi := hw.increment hs (h.increment hw')
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iterate A z u a n r t) _).trans ?_
  linarith only [hi, h.near hw']

variable [∀ r, CompleteSpace (T r)]

theorem next_piece (h : Approx J u a n) (hv : Travel v u) (hs : Small a C R) :
    Piece J u (width a (n+1)) (iterate A z u a (n+1)) := by
  refine ⟨fun _ _ hw => h.piece.step_continuous hv (hw.extend (hs.width_lt n).le),
    ?_, fun _ _ _ hw => h.piece.step_project hv (hw.extend (hs.width_lt n).le)⟩
  intro r t hw
  rw [mem_closedBall, dist_eq_norm]
  exact (h.next_near hs hw).trans ((hs.radius_le _).trans (half_le_self hs.size.le))

theorem succ (h : Approx J u a n) (hv : Travel v u) (hs : Small a C R) :
    Approx J u a (n+1) := by
  have hp := h.next_piece hv hs
  refine ⟨hp, fun _ _ hw => h.next_near hs hw, ?_⟩
  intro r t hw
  have hi := hp.contract h.piece hv hs.constant.le (hs.budget_nonneg n)
    (hs.width_lt n).le h.increment hw
  refine hi.trans ?_
  rw [pow_two, ← mul_assoc (4 * C * budget R n)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hs.contract n) hw.positive.le) hw.base.le

end Approx

theorem Reserve.approx [∀ r, CompleteSpace (T r)] (J : Reserve A z C R) (hv : Travel v u)
    (hs : Small a C R) (n : ℕ) : Approx J u a n := by
  induction n with
  | zero => exact Approx.zero J hv hs
  | succ n ih => exact ih.succ hv hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale
end
