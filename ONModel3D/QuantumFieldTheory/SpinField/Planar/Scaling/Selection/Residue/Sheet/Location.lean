module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet.Peak
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a true discounted peak the detector displacement is large.
A fixed number of steps towards the center preserve this lower bound
and gain a discount independent of the length of the window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet

open Filter Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
    {γ a e p A B C D : ℝ} {d : ℤ → ℝ} {j : ℤ} {N : ℕ}

theorem exists_offset (hγ : 0 < γ) (A B : ℝ) :
    ∃ N : ℕ, 4 * A * (B * exp (-(γ * N))) < 1 := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  have hu := (ht.const_mul B).const_mul (4 * A)
  rw [mul_zero, mul_zero] at hu
  exact (hu.eventually_lt_const zero_lt_one).exists

private theorem moving_lower (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (he : D ≤ e)
    (hsmall : A * (1 + 2*C) * e ≤ 1/2) {x y : E}
    (hr : D ≤ A * (‖x‖ + D ^ 2)) (hm : ‖y-x‖ ≤ ‖x‖ / 2 + C * D ^ 2) :
    D ≤ 4 * A * ‖y‖ := by
  have ht : A * (1 + 2*C) * D ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans hsmall
  rw [norm_sub_rev] at hm
  have hx : ‖x‖ ≤ 2 * ‖y‖ + 2 * C * D ^ 2 := by
    linarith only [hm, norm_le_norm_sub_add x y]
  linarith only [hr, mul_le_mul_of_nonneg_left hx hA, mul_le_mul_of_nonneg_right ht hD]

private theorem toward (hj : N ≤ j.natAbs) :
    ∃ l : ℤ, l.natAbs ≤ N ∧ (j+l).natAbs + N = j.natAbs := by
  by_cases h : 0 ≤ j
  · exact ⟨-(N : ℤ), by omega, by omega⟩
  exact ⟨N, by omega, by omega⟩

theorem Peak.control (h : Peak d γ a e p j) {y : ℤ → E}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : A * (1 + 2*C) * e ≤ 1/2)
    (hN : 4 * A * (B * exp (-(γ * N))) < 1)
    (hd : ∀ l, offset γ l ≤ span a → ‖y l‖ ≤ B * d l)
    (hr : ∀ l H, Admissible d γ a e l H → d l ≤ A * (‖y l‖ + H ^ 2))
    (hm : ∀ l H, Admissible d γ a e l H → ∀ t : ℤ, t.natAbs ≤ N →
      ‖y (l+t) - y l‖ ≤ ‖y l‖ / 2 + C * H ^ 2) :
    p ≤ a + 4 * A * ‖y 0‖ := by
  rcases le_or_gt p a with hp | hp
  · exact hp.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hv, ha⟩ := h.at_peak hp
  have hD := h.positive.trans_le ha.floor
  have hb (l : ℤ) (hl : l.natAbs ≤ N) : d j ≤ 4 * A * ‖y (j+l)‖ :=
    moving_lower hA hC hD.le ha.upper hsmall (hr _ _ ha) (hm _ _ ha l hl)
  rcases le_total j.natAbs N with hj | hj
  · have hu := hb (-j) (by rwa [Int.natAbs_neg])
    rw [add_neg_cancel] at hu
    rw [hv]
    exact (mul_le_of_le_one_left hD.le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (offset_nonneg h.discount.le _)))).trans
      (hu.trans (le_add_of_nonneg_left h.positive.le))
  obtain ⟨l, hl, he⟩ := toward hj
  have hdiff : offset γ (j+l) + γ * N = offset γ j := by
    rw [offset, offset, ← mul_add, ← Nat.cast_add, he]
  have hu : offset γ (j+l) ≤ span a := by
    exact (le_add_of_nonneg_right (mul_nonneg h.discount.le (Nat.cast_nonneg N))).trans
      (hdiff.le.trans h.mem)
  have hs : d (j+l) ≤ exp (-(γ*N)) * d j := by
    apply (h.distance _ hu).trans_eq
    rw [hv, ← mul_assoc, ← exp_add, ← hdiff]
    congr 2
    ring
  have ht := (hb l hl).trans (mul_le_mul_of_nonneg_left
    ((hd _ hu).trans (mul_le_mul_of_nonneg_left hs hB)) (by positivity))
  rw [← mul_assoc B, ← mul_assoc] at ht
  exact (not_lt_of_ge ht (mul_lt_of_lt_one_left hD hN)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet
