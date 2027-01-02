module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Density
import Mathlib.Tactic.Positivity

/-! Measure the test itself on the original cylinder. Revealing the letters in its support does not change its moment, even when some revealed outcomes have mass zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open UniqueCFT.Report (Law)

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Model Ω}
    {F : Ω → Direction} {k n : ℕ} {Z : ℝ}

theorem reveal_moment (Q : Model Ω) (p : Ω → I) (f : I → Direction) (k n : ℕ) :
    moment Q (Kernel.reveal p) k n f = ∑ a, Q.base a * testNorm k 1 (f (p a))^n := by
  simp only [moment,Model.charge,Model.mass,Kernel.reveal,sum_mul]
  rw [sum_comm]
  simp

theorem reveal_le (p : Ω → I) (f : I → Direction) (he : report (Kernel.reveal p) f = F)
    (h : BoundedJet (baseline Q) k n Z F) :
    moment Q (Kernel.reveal p) k n f ≤ Z^n := by
  rw [Kernel.report_reveal] at he
  rw [reveal_moment]
  have hp := h.bound
  rw [← he] at hp
  simpa only [Law.mean,baseline,Function.comp_apply,abs_of_nonneg (apply_nonneg ..)] using hp

theorem report_cost (Q : Model Ω) (P : Kernel Ω I) (f : I → Direction)
    (k n : ℕ) :
    (∑ a, Q.base a * testNorm k 1 (report P f a)^n) ≤ moment Q P k n f := by
  simp only [moment,Model.charge,Model.mass,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum]
  have hn (i : I) := apply_nonneg (testNorm k 1) (f i)
  have he : testNorm k 1 (report P f a) ≤ ∑ i, P.prob a i * testNorm k 1 (f i) := by
    refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
    exact (scaled ..).trans_eq (by rw [abs_of_nonneg (P.nonneg ..)])
  have hj := Probe.jensen (P.nonneg a) (P.total a) (fun i => testNorm k 1 (f i)) n
  rw [abs_of_nonneg ((apply_nonneg ..).trans he)] at hj
  simp only [abs_of_nonneg (hn _)] at hj
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (apply_nonneg ..) he n).trans hj)
    (Q.positive a).le

theorem reported (P : Kernel Ω I) (f : I → Direction) (hZ : 0 ≤ Z)
    (h : moment Q P k n f ≤ Z^n) :
    BoundedJet (baseline Q) k n Z (report P f) := by
  refine ⟨hZ,?_⟩
  simpa only [Law.mean,baseline,abs_of_nonneg (apply_nonneg ..)] using
    (report_cost Q P f k n).trans h

theorem moment_short (Q : Model Ω) (P : Kernel Ω I) (f : I → Direction) (k : ℕ) :
    moment Q P k 12 f ≤ 1 + moment Q P k 36 f := by
  rw [← Q.charge_total P,moment,moment,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hq := Q.charge_nonneg P i
  have hn := apply_nonneg (testNorm k 1) (f i)
  rcases le_total (testNorm k 1 (f i)) 1 with h|h
  · exact (mul_le_of_le_one_right hq (pow_le_one₀ hn h)).trans
      (le_add_of_nonneg_right (mul_nonneg hq (pow_nonneg hn _)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 12 ≤ (36:ℕ))) hq).trans
    (le_add_of_nonneg_left hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
