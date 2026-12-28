module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Short
import Mathlib.Tactic.Linarith

/-! A comparison measured by drift on the same control. The result is
uniform over all times. It also compares two controls with a common end
point, without a visit assumption on that point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow.Short

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    [∀ r, CompleteSpace (T r)] {P Q : Flow E T} {A A' : Operator E T} {k : ℕ} {C e : ℝ}

/-- Replace the evaluated polynomial by the stationary drift. The resulting
term proportional to the length is absorbed on the same path. -/
theorem cost (h : P.Short A k C e) :
    Travel.cost P.velocity P.moving k e ≤ 2 * Travel.cost P.velocity P.stationary k e := by
  have hr : ContinuousOn P.stationary (Icc 0 1) := h.drift.continuous_reference.norm
  have hm := h.path.cost_le (k := k) (e := e) h.continuous hr
    (fun t ht => (norm_le_norm_sub_add (P.drift.actual (P.v t)) (P.drift.reference t)).trans
      ((add_le_add_left (h.drift_gap ht) _).trans_eq (add_comm _ _)))
  linarith only [hm, mul_le_mul_of_nonneg_right h.short.le h.cost_nonneg, h.cost_nonneg]

theorem compare_moving (h : P.Short A k C e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.table 1).gap P.v t + P.drift.gap P.v t ≤
      10 * C * Travel.cost P.velocity P.moving k e := by
  linarith only [h.table ht, h.drift_gap ht]

theorem compare (h : P.Short A k C e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.table 1).gap P.v t + P.drift.gap P.v t ≤
      20 * C * Travel.cost P.velocity P.stationary k e := by
  linarith only [h.compare_moving ht, mul_le_mul_of_nonneg_left h.cost h.positive.le]

/-- At a genuine second visit, an independent translation estimate replaces
the moving Taylor polynomials with the actual values. -/
theorem endpoint (h : P.Short A k C e) {Y : T 1} {g : E} {R : ℝ}
    (hR : ‖Y - (P.table 1).actual (P.v 1)‖ + ‖g - P.drift.actual (P.v 1)‖ ≤ R) :
    ‖Y - (P.table 1).reference 1‖ + ‖g - P.drift.reference 1‖ ≤
      R + 20 * C * Travel.cost P.velocity P.stationary k e := by
  have hi := h.compare (right_mem_Icc.mpr zero_le_one)
  unfold Row.gap at hi
  linarith only [hi, hR,
    norm_sub_le_norm_sub_add_norm_sub Y ((P.table 1).actual (P.v 1)) ((P.table 1).reference 1),
    norm_sub_le_norm_sub_add_norm_sub g (P.drift.actual (P.v 1)) (P.drift.reference 1)]

/-- Comparison for two paths from the same moving polynomials. -/
theorem common_end (h : P.Short A k C e) (h' : Q.Short A' k C e)
    (hY : (P.table 1).actual = (Q.table 1).actual) (hg : P.drift.actual = Q.drift.actual)
    (hv : P.v 1 = Q.v 1) :
    ‖(P.table 1).reference 1 - (Q.table 1).reference 1‖ +
      ‖P.drift.reference 1 - Q.drift.reference 1‖ ≤
      20 * C * (Travel.cost P.velocity P.stationary k e +
        Travel.cost Q.velocity Q.stationary k e) := by
  have hi := h.compare (right_mem_Icc.mpr zero_le_one)
  rw [Row.gap, Row.gap, hY, hg, hv, norm_sub_rev, norm_sub_rev (Q.drift.actual _)] at hi
  exact (h'.endpoint hi).trans_eq (mul_add _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow.Short
