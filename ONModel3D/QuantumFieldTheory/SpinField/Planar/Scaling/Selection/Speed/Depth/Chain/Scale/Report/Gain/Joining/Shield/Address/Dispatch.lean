module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Report

/-! Change only the reported address of a signed insertion, before summing the contributions of distinct legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Acceleration.Start.Local (budget budget_nonneg Row)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u v r B C K H c t : ℝ} {X Y U V : Finset Site} {a η θ : Wide}
    {w z : Flow.Family} {n m : ℕ} {i : Item} {x y : Site}

def send (x : Site) : N (Site × Fiber F u r X) →L[ℝ] N (Site × Fiber F u r X) :=
  N.reindex (fun p => (x,p.2)) (measurable_const.prodMk measurable_snd)

def fixed (x : Site) (f : Table.Map (Site × Fiber F u r X)) :=
  N.pre (fun p : Site × Fiber F u r X => (x,p.2))
    (measurable_const.prodMk measurable_snd) f

theorem send_eval (x : Site) (μ : N (Site × Fiber F u r X))
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (send x μ) f = N.eval _ μ (fixed x f) := N.eval_reindex ..

theorem fixed_apply (x : Site) (f : Table.Map (Site × Fiber F u r X))
    (p : Site × Fiber F u r X) : fixed x f p = f (x,p.2) := N.pre_apply ..

theorem send_bound (x : Site) (μ : N (Site × Fiber F u r X)) : ‖send x μ‖ ≤ ‖μ‖ :=
  N.reindex_bound _ _ _

theorem send_test {P : Fiber F u r X → N (Site × Fiber F u r X)}
    (h : ∀ f, Measurable fun w => N.eval _ (P w) f)
    {g : Fiber F u r X → Site} (hg : Measurable g) (f : Table.Map (Site × Fiber F u r X)) :
    Measurable fun w => N.eval _ (send (g w) (P w)) f := by
  have ht : Measurable fun p : Fiber F u r X × Site => N.eval _ (P p.1) (fixed p.2 f) :=
    measurable_from_prod_countable_left fun x => h (fixed x f)
  simpa only [send_eval,Function.comp_def,id_eq] using! ht.comp (measurable_id.prodMk hg)

def atPoint (v : ℝ) (m : ℕ) (w : Fiber F u r X) :=
  report F u v r X (Contact.leg w.val m)

theorem point_meas (v : ℝ) (m : ℕ) :
    Measurable (atPoint (F := F) (u := u) (r := r) (X := X) v m) :=
  (measurable_report ..).comp ((measurable_slot _).comp measurable_subtypeVal)

def atMark (v : ℝ) (m : ℕ) (w : Fiber F u r X) :=
  report F u v r X (slot w.val m)

theorem mark_meas (v : ℝ) (m : ℕ) :
    Measurable (atMark (F := F) (u := u) (r := r) (X := X) v m) :=
  (measurable_report ..).comp ((measurable_slot _).comp measurable_subtypeVal)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
