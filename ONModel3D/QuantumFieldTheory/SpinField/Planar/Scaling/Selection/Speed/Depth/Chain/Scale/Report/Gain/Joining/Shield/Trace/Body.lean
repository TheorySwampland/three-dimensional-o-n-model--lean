module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Bare

/-! Retain both the positions visited by the operation and the values read from the private alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}

abbrev State (I Z : Type) (F : Frame κ) (u r : ℝ) (X : Finset Site) :=
  Label I Z × Mark F u r X

def sites (w : State I Z F u r X) := w.2.1

def forget (w : State I Z F u r X) : Label.State I Z F u r X := (w.1,w.2.2)

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem measurable_sites : Measurable (sites (I := I) (Z := Z) (F := F)
    (u := u) (r := r) (X := X)) := measurable_fst.comp measurable_snd

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem measurable_forget : Measurable (forget (I := I) (Z := Z) (F := F)
    (u := u) (r := r) (X := X)) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

structure Kernels (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] (F : Frame κ)
    (u r : ℝ) (X : Finset Site) (η θ : Wide) (B C K : ℝ) where
  ordinary : Finset I → Bare F u r X η θ B
  localPart : Finset I → I → Z → Bare F u r X η θ C
  ordinary_priced : ∀ S, (ordinary S).Natural
  local_priced : ∀ S i z, (localPart S i z).Natural
  positive : 0 ≤ K
  total : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j S (w : Fiber F u r X),
    ∑ i ∈ Sᶜ, ∑ z, ‖(localPart S i z).run a j w‖ ≤
      (X.card + Slot.size F w.val) * K^(j+1)

def lift (l : Label I Z) : N (Mark F u r X) →L[ℝ] N (State I Z F u r X) :=
  N.reindex (Prod.mk l) (measurable_const.prodMk measurable_id)

variable (P : Kernels I Z F u r X η θ B C K)

def run (a : Wide) (j : ℕ) (w : State I Z F u r X) : N (State I Z F u r X) :=
  lift w.1 ((P.ordinary w.1.seen).visit a j w.2) +
    ∑ i ∈ w.1.seenᶜ, ∑ z, lift (w.1.add i z) ((P.localPart w.1.seen i z).visit a j w.2)

theorem test (a : Wide) (j : ℕ) (f : Table.Map (State I Z F u r X)) :
    Measurable fun w => N.eval _ (run P a j w) f := by
  refine measurable_from_prod_countable_right fun Y => ?_
  simp only [run,lift,map_add,_root_.add_apply,map_sum,_root_.sum_apply,N.eval_reindex]
  refine ((P.ordinary Y.seen).test_visit a j
    (N.pre (Prod.mk Y) (measurable_const.prodMk measurable_id) f)).add ?_
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun z _ =>
    (P.localPart Y.seen i z).test_visit a j
      (N.pre (Prod.mk (Y.add i z)) (measurable_const.prodMk measurable_id) f)

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
