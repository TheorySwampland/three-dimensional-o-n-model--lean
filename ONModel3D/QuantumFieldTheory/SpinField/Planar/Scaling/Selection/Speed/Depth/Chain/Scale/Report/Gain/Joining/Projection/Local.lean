module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Prefix
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Box

/-! Compare the negative conditional logarithms of a local prefix
and a larger prefix. The variation is averaged before the logarithm
is estimated using the positive one-cell floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open Draw (Task)
variable {Ω Θ A B C E : Type} {m s R R' j l n : ℕ}
    {t : Θ} {e : Task s R} {x z : Ω}
    {W : Tape Ω Θ A B C E s m R}

variable [Fintype Ω] [Fintype Θ] [Fintype C] {J : Joint Ω Θ A B R' R}
    {κ ε : ℝ}

theorem rate_error (hn : l ≤ n) (h : Deep J.Q.mass (W.ports j t e) e.2.val 0 l ε) :
    J.Q.mean (fun x => |W.rate J j n t e x - W.rate J j l t e x|) ≤ ε := by
  refine le_trans ?_ (h _ _ _ (prefix_test W j l n t e))
  unfold UniqueCFT.Report.Law.mean Trace.cost
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (J.Q.positive y).le
  change |W.rate J j n t e y - W.rate J j l t e y| ≤ _
  rw [← history_rate W J j l n hn t e y]
  exact single_le_sum (f := fun a =>
    |Trace.conditional univ J.Q.mass (history W j l n t e) (W.value e) (history W j l n t e y) a -
      Trace.conditional univ J.Q.mass (W.key j l t e) (W.value e) (W.key j l t e y) a|)
    (fun _ _ => abs_nonneg _) (mem_univ (W.value e y))

theorem log_error (hn : l ≤ n) (hκ : 0 < κ) (hb : ∀ n x, κ ≤ W.rate J j n t e x)
    (h : Deep J.Q.mass (W.ports j t e) e.2.val 0 l ε) :
    J.Q.mean (fun x => |log (W.rate J j l t e x) - log (W.rate J j n t e x)|) ≤ κ⁻¹*ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate_error hn h) (inv_nonneg.mpr hκ.le))
  rw [← J.Q.mean_const_mul]
  refine J.Q.mean_mono fun y => ?_
  rw [abs_sub_comm,← div_eq_inv_mul]
  exact StatisticalMechanics.PhaseDiagram.Quenched.abs_log_sub_log_le hκ (hb _ y) (hb _ y)

/-- The first-moment price of truncating every grade at a fixed site.
The private log term is unchanged, even for a corrected channel. -/
theorem prefix_error (hn : l ≤ n) (hκ : 0 < κ) (i : Cell R)
    (hb : ∀ a n x, κ ≤ W.rate J j n t (a,i) x)
    (h : ∀ a, Deep J.Q.mass (W.ports j t (a,i)) i.val 0 l ε) :
    J.Q.mean (fun x => |W.fee J j l t i x - W.fee J j n t i x|) ≤
      s*(κ⁻¹*ε) := by
  let f (a : Fin s) (y : Ω) :=
    log (W.rate J j l t (a,i) y) - log (W.rate J j n t (a,i) y)
  refine le_trans (b := J.Q.mean (fun y => ∑ a, |f a y|)) ?_ ?_
  · refine J.Q.mean_mono fun y => ?_
    rw [Tape.fee,Tape.fee,sub_sub_sub_cancel_left,abs_sub_comm,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [J.Q.mean_sum univ (fun a y => |f a y|)]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun a _ => log_error hn hκ (hb a) (h a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
