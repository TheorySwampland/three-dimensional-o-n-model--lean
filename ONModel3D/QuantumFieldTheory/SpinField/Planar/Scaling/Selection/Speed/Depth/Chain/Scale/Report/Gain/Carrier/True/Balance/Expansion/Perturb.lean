module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace the likelihood by a local energy plus one exterior word
inside an arbitrary posterior coefficient. This step uses no separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

open Meet.Taylor (logCost ratioCost)
open Meet.Reading (positive)
open Recovery.Layer.Band.Tree (le_combine)
variable {u l t r : ℕ} {e y : ℝ}

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open UniqueCFT.Report
variable {X Z : Type} [Fintype X] {u₀ : X → Z} {j₀ : ℕ}

theorem response_change {E F W : X → ℝ} {v : Law X}
    (hk : 0 < k) (hclip : Fibre.loss t*4^t ≤ P.H)
    (he : ∀ x, |E x| ≤ P.H^6) (hf : ∀ x, |F x| ≤ P.H^6)
    (hw : ∀ x, |W x| ≤ P.H^6)
    (h : Moment v (2^(t+1)*(2^t*k)) (P.err 27) (E-F)) (u₀ : X → Z) :
    Moment v k (P.err (6*(t+1)+22))
      (fun x => Fibre.response v u₀ t E W x - Fibre.response v u₀ t F W x) := by
  have hd : P.err 27 = P.err 21*P.H^6 := by rw [mul_comm,P.err_mul]
  rw [hd] at h
  have hz : Moment v (2^(t+1)*(2^t*k)) (P.err 21*P.H^6) (W-W) := by
    exact Moment.uniform _ _ (mul_nonneg (P.err_nonneg _) (P.pow_pos _).le)
      (by intro x; rw [sub_self,Pi.zero_apply,abs_zero]; exact mul_nonneg (P.err_nonneg _) (P.pow_pos _).le)
  have hu := Fibre.change_bound (n := t) u₀ hk (P.err_nonneg 21)
    (Moment.uniform _ _ (P.pow_pos _).le he) (Moment.uniform _ _ (P.pow_pos _).le hf)
    (Moment.uniform _ _ (P.pow_pos _).le hw) h hz
  refine hu.mono ?_
  have hh := mul_le_mul_of_nonneg_right hclip
    (mul_nonneg (P.err_nonneg 21) (P.pow_pos (6*(t+1))).le)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [pow_mul,pow_succ]
    ring
  rw [mul_comm (P.err 21),P.err_mul,P.err_next]

theorem Boundary.perturb {v : Law (Word X N)} {E F W : Word X N → ℝ}
    (h : Boundary P v j n E F) (hk : 0 < k) (hj : 2^(t+1)*(2^t*k) ≤ j)
    (hc : Fibre.loss t*4^t ≤ P.H) (he : ∀ x, |E x| ≤ P.H^6)
    (hf : ∀ x, |F x| ≤ P.H^4) (hw : ∀ x, |W x| ≤ P.H^6) (u₀ : Word X N → Z) :
    ∃ B : Word X N → ℝ, Outside n B ∧ (∀ x, |B x| ≤ P.H^5) ∧
      Moment v k (P.err (6*(t+1)+22))
        (fun x => Fibre.response v u₀ t E W x - Fibre.response v u₀ t (F+B) W x) := by
  obtain ⟨B,hB,hb,hE⟩ := h
  have hu : 0 < P.err 26 := mul_pos (P.pow_pos _) P.positive
  refine ⟨B,hB,hb,response_change hk hc he (fun x => P.abs_add (hf x) (hb x)) hw ?_ u₀⟩
  exact (hE.lower hu (by positivity) hj).mono (P.err_increase (by norm_num) 26)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
