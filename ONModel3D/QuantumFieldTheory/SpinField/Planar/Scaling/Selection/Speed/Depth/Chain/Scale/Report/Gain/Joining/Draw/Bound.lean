module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A deterministic estimate for the adjusted log ratio.
Only the fine law, the complete cell kernel and the short
conditional probabilities need lower bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)
open Real (log)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}

def price (n R' R : ℕ) (κ D : ℝ) :=
  2*((box (8*R')).card * |log κ| + (box (8*R)).card*D) + (n:ℝ)*(2*|log κ|)

omit [Nonempty V] in
theorem Tape.Presents.log_mass (h : W.Presents J u v F p l L' L κ D) (hκ : 0 < κ)
    (x : Ω) : |log (J.Q.mass x)| ≤ (box (8*R')).card * |log κ| + (box (8*R)).card*D := by
  have hp := Real.log_le_log (pow_pos hκ _) (h.floor.entries _ (J.X x))
  rw [Real.log_pow] at hp
  have hf : -((box (8*R')).card * |log κ|) ≤ log (entries u (box (8*R')) (J.X x)) := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg _)).trans hp
  have he : -((box (8*R)).card*D) ≤ ∑ i, W.logK (W.cell i x) := by
    have hh := sum_le_sum (s := (univ : Finset (Cell R))) (f := fun _ => -D)
      (fun i _ => (abs_le.mp (h.bounded (W.cell i x))).1)
    simpa only [Cell,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_neg] using hh
  rw [abs_of_nonpos (Real.log_nonpos (J.Q.positive x).le (J.Q.le_one x)),h.likelihood]
  linarith only [hf,he]

variable [Fintype C]

namespace Schedule

variable (h : Schedule W p l t H f r)
    (hw : W.Presents J u v F p l L' L κ D) (hκ : 0 < κ)

include h hw hκ

omit [Nonempty V] in
theorem log_rate (j : Fin n) (x : Ω) :
    |log (W.rate J p l t (r.task j) x)| ≤ |log κ| := by
  let P := r.process W p l t
  have hf : κ ≤ W.rate J p l t (r.task j) x :=
    hw.lower t _ (box_subset (by omega) (h.center j)) _ _
  have hs : W.rate J p l t (r.task j) x ≤ 1 := by
    exact (single_le_sum (f := P.localRate J.Q j x) (fun _ _ => P.local_nonneg _ _ _ _)
      (mem_univ (P.mark j x))).trans_eq (P.local_total _ _ _)
  rw [abs_of_nonpos (Real.log_nonpos (hκ.le.trans hf) hs)]
  exact (neg_le_neg (Real.log_le_log hκ hf)).trans (neg_le_abs _)

omit [Nonempty V] in
theorem difference_bound (x z : Ω) :
    |(r.process W p l t).difference J.Q x z| ≤ price n R' R κ D := by
  let G (j : Fin n) (y : Ω) := log (W.rate J p l t (r.task j) y)
  have ht : |∑ j, (G j x-G j z)| ≤ (n:ℝ)*(2*|log κ|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hl (j : Fin n) : |G j x-G j z| ≤ 2*|log κ| := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (h.log_rate hw hκ _ _) (h.log_rate hw hκ _ _))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => hl j)
  unfold Experiment.difference price
  refine (abs_sub _ _).trans (add_le_add ?_ ht)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hw.log_mass hκ x) (hw.log_mass hκ z))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
