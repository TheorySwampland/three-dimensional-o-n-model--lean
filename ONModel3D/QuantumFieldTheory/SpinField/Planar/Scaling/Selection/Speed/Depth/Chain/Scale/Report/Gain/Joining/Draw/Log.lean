module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Sample
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic comparison with the exact marginal ratio.
The right record pays a conditional variation for each local
logarithm. The change of the shared marginal is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (conditional joint)
open scoped Classical
open Real (log)

namespace Experiment

variable {Ω Y B A I : Type} [Fintype Ω] {n : ℕ}
    {P : Experiment Ω (Y × B) A I n} {Q : Law Ω} {f g : Ω → ℝ}
    {x z : Ω} {y v : Y}

def difference (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (x z : Ω) :=
  log (Q.mass x) - log (Q.mass z) - ∑ j,
    (log (P.localRate Q j x (P.mark j x)) - log (P.localRate Q j z (P.mark j z)))

def loss (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (x : Ω) :=
  ∑ j, |P.ratio Q j x-1|

theorem loss_nonneg (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (x : Ω) :
    0 ≤ P.loss Q x := sum_nonneg fun _ _ => abs_nonneg _

theorem log_weight (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (x : Ω) :
    log (P.weight Q 0 x) ≤ P.loss Q x := by
  rw [weight,tail_zero,Real.log_prod (fun j _ => (P.ratio_pos Q j x).ne')]
  exact sum_le_sum fun j _ =>
    (Real.log_le_sub_one_of_pos (P.ratio_pos Q j x)).trans (le_abs_self _)

theorem Regular.log_start (h : P.Regular) (Q : Law Ω) (x : Ω) :
    log (Q.mass x) + log (P.weight Q 0 x) = log (P.massAt Q x) +
      ∑ j, log (P.localRate Q j x (P.mark j x)) := by
  rw [← Real.log_mul (Q.positive x).ne' (P.weight_pos Q _ _).ne',h.density,
    massAt,Real.log_mul (mass_pos Q P.start x).ne'
      (prod_pos (s := univ) fun j _ => P.local_pos Q j x).ne',
    Real.log_prod (fun j _ => (P.local_pos Q j x).ne')]

theorem Regular.log_bound (h : P.Regular) (hy : 0 < P.marginal Q y)
    (hv : 0 < P.marginal Q v) (x z : Ω) :
    P.difference Q x z ≤ log (P.marginal Q y/P.marginal Q v) +
      P.loss Q z + (P.correction Q y v x z-1) := by
  have hx := P.massAt_pos Q x
  have hz := P.massAt_pos Q z
  have ha := div_pos hx hz
  have hb := div_pos hy hv
  have hc := P.weight_pos Q 0 x
  have ht : log (P.correction Q y v x z) ≤ P.correction Q y v x z-1 :=
    Real.log_le_sub_one_of_pos (div_pos (div_pos ha hb) hc)
  rw [difference,sum_sub_distrib]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (P.log_weight Q z)) ht)
  rw [correction,Real.log_div (div_pos ha hb).ne' hc.ne',Real.log_div ha.ne' hb.ne',
    Real.log_div hx.ne' hz.ne']
  linarith only [h.log_start Q x,h.log_start Q z]

variable [Fintype A]

theorem Regular.expected_loss (h : P.Regular) (Q : Law Ω) : Q.mean (P.loss Q) = ∑ j, P.toll Q j := by
  rw [show P.loss Q = fun x => ∑ j, |P.ratio Q j x-1| from rfl,
    Q.mean_sum univ (fun j x => |P.ratio Q j x-1|)]
  exact sum_congr rfl fun j _ => h.charge Q j

theorem Regular.comparison (h : P.Regular) (hp : P.Possible y v) (hp' : P.Possible v y)
    (hy : 0 < P.marginal Q y) (hv : 0 < P.marginal Q v) :
    (sample h Q y v).mean (P.difference Q) ≤ log (P.marginal Q y/P.marginal Q v) +
      ∑ z, P.posterior Q v z * P.loss Q z := by
  let T := sample h Q y v
  have hb : T.mean (P.correction Q y v) = 1 := by
    unfold T Trial.Sample.mean Reflect.Trial.payment
    rw [h.prob hp hv]
    simp_rw [balance hy hv]
    rw [sum_comm]
    exact plain_total hp' hy
  let a := log (P.marginal Q y/P.marginal Q v)
  refine le_trans (T.mono (G := fun x z => a+P.loss Q z+(P.correction Q y v x z-1))
    fun x z _ => h.log_bound hy hv x z) ?_
  rw [T.add (fun _ z => a+P.loss Q z) (fun x z => P.correction Q y v x z-1),
    T.sub _ (fun _ _ => 1),hb,T.constant,sub_self,add_zero,
    T.add (fun _ _ => a) (fun _ z => P.loss Q z),T.constant]
  exact (congrArg (a+·) (h.right hp hv (P.loss Q))).le

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
