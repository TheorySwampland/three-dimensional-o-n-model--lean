module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Stage
import Mathlib.Data.Fin.Rev

/-! Phase averaging of each translated prefix. Only the marginal
law of the predecessors at each grade is used, so the phases can agree
at all stages in a cell. -/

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

open History (Stage grade atIndex Disclosure origin)
open UniqueCFT.Report (Law)

variable {Ω Θ A B C E : Type} {m R R' j n : ℕ} {l : List (Stage C)}
    {W : Tape Ω Θ A B C E l.length m R} {i : Cell R}

private theorem ordered_sum {V : Finset Site} [Fintype C]
    (μ : Schedule) (P : Law (↥V → C)) (x : ↥V → C) (i : Site) (l : List (Stage C)) :
    History.fee μ P x i l = ∑ a : Fin l.length,
      μ.change V i (fun S => log ((l.get a).prob P x S)) := by
  induction l with
  | nil => simp [History.fee]
  | cons s l ih =>
    rw [History.fee,ih]
    change _ = ∑ a : Fin (l.length+1), μ.change V i (fun S => log (((s :: l).get a).prob P x S))
    exact (Fin.sum_univ_succ (fun a : Fin (l.length+1) =>
      μ.change V i (fun S => log (((s :: l).get a).prob P x S)))).symm

theorem grade_sum {V : Finset Site} [Fintype C]
    (μ : Schedule) (P : Law (↥V → C)) (x : ↥V → C) (i : Site) (l : List (Stage C)) :
    History.fee μ P x i l = ∑ a : Fin l.length,
      μ.change V i (fun S => log ((atIndex l a).prob P x S)) := by
  rw [ordered_sum]
  exact (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin l.length)) (fun a =>
    μ.change V i (fun S => log ((l.get a).prob P x S)))).symm

variable [Fintype Ω] [Fintype Θ] [Fintype C] {J : Joint Ω Θ A B R' R}
    {P : Law (Word C n)} {μ : Schedule}

/-- Each translated word uses the same schedule at its own origin. -/
def Phased {s : ℕ} (W : Tape Ω Θ A B C E s m R) (θ : Law Θ) (j : ℕ) (μ : Schedule)
    (n : ℕ) (i : Cell R) : Prop :=
  ∀ a : Fin s, ∀ f : Finset Site → ℝ,
    θ.mean (fun t => f (Phase.before j (box n) 0 (W.phase t a + i.val))) =
      μ.mean (box n) 0 f

theorem fee_average (h : Disclosure W.letter l) (hg : W.grade = grade l)
    (hw : Trace.window n i.val ⊆ box (8*R)) (hp : Image J.Q P (view W hw))
    (ht : Phased W J.θ j μ n i) (x : Ω) :
    J.θ.mean (fun t => W.fee J j n t i x) =
      W.logK (W.cell i x) + History.fee μ P (view W hw x) 0 l := by
  let g (a : Fin l.length) (t : Θ) := -log (W.rate J j n t (a,i) x)
  have he (t : Θ) : W.fee J j n t i x = W.logK (W.cell i x) + ∑ a, g a t := by
    simp only [Tape.fee,g,sum_neg_distrib,sub_eq_add_neg]
  simp_rw [he]
  rw [J.θ.mean_add,J.θ.mean_const,J.θ.mean_sum univ g,grade_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  refine Eq.trans ?_ (ht a (fun S =>
    log ((atIndex l a).prob P (view W hw x) S) -
      log ((atIndex l a).prob P (view W hw x) (insert 0 S))))
  exact congrArg J.θ.mean (funext fun t => rate_change h hg hw hp j t a x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
