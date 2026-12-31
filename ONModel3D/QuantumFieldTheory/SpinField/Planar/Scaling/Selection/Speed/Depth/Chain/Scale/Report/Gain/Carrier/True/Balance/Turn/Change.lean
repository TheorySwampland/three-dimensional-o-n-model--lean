module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Tilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace the input likelihood and central test together in one normalized coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {P : Precision} {X I : Type} [Fintype X] {p : Law X}
    {d i k j : ℕ} {E F G W : X → ℝ}

theorem Moment.reduce_order (h : Moment p j (P.err i) F) (hk : 0 < k) (hj : k ≤ j) :
    Moment p k (P.err (i+1)) F :=
  (h.lower (mul_pos (P.pow_pos i) P.positive) hk hj).mono (P.err_increase (by norm_num) i)

theorem Moment.error_zero (p : Law X) (P : Precision) (k i : ℕ) (F : X → ℝ) :
    Moment p k (P.err i) (F-F) := by
  rw [sub_self]
  exact Moment.uniform _ _ (P.err_nonneg i) fun x => by
    rw [Pi.zero_apply,abs_zero]
    exact P.err_nonneg i

theorem Moment.response_diff (u : X → I) (hk : 0 < k) (hu : Fibre.Budget P d)
    (hj : Fibre.order d k ≤ j) (he : ∀ x, |E x| ≤ P.H^12)
    (hf : ∀ x, |F x| ≤ P.H^12) (hw : ∀ x, |W x| ≤ P.H^12)
    (h₁ : Moment p j (P.err 40) (E-F)) (h₂ : Moment p j (P.err 40) (G-W)) :
    Moment p k (P.err (12*(d+1)+41))
      (fun x => Fibre.response p u d E G x - Fibre.response p u d F W x) := by
  rw [fibre_order] at hj
  have ha : P.err 41 ≤ P.err 40*P.H^12 := by
    rw [mul_comm,P.err_mul]
    exact P.err_mono (by decide)
  have hi := Fibre.change_bound u (n := d) hk (P.err_nonneg 40)
    (Moment.uniform _ _ (P.pow_pos _).le he) (Moment.uniform _ _ (P.pow_pos _).le hf)
    (Moment.uniform _ _ (P.pow_pos _).le hw)
    ((h₁.reduce_order (by positivity) hj).mono ha)
    ((h₂.reduce_order (by positivity) hj).mono ha)
  refine hi.mono ?_
  have hh := mul_le_mul_of_nonneg_right hu.clipping
    (mul_nonneg (P.err_nonneg 40) (P.pow_pos (12*(d+1))).le)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [pow_mul,pow_succ]
    ring
  rw [mul_comm (P.err 40),P.err_mul,P.err_next]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
