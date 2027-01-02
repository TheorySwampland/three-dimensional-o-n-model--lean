module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Contact

/-! Preserve the sum over all contact chain lengths. Only the reported site is chosen by the smaller ball. -/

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

variable {d : ℕ} {b : Contact.End F} {j : Fin d}
    {q : Table.Map (Contact.Index d)} {L : Contact.Key F d → ℝ → Table.Map (Contact.Index d)}

def correction (v : ℝ) (p : Contact.Setup F T u) (b : Contact.End F) (j : Fin d)
    (a : Wide) (q : Table.Map (Contact.Index d)) (hq : ‖q‖ ≤ K) (X : Finset Site) (r : ℝ) :
    Slice F u r X (Contact.Setup.fee F T K) :=
  Slice.series (fun n => point v (p.layer b j a q hq X r n)) (Contact.Setup.sum_fee F T K)

def contact (v : ℝ) (e : Contact.Plan F L K t) (p : Contact.Setup F T u)
    (hc : 1 ≤ c) (hw : η.val < θ.val) (r : ℝ) (X : Finset Site) :
    Bare F u r X η θ (Contact.rate F T K d) :=
  Slice.bare hw (Contact.rate_one F T e.one d) fun a n =>
    (Slice.total fun i : Contact.Key F d =>
      (((correction v p i.1 i.2 a ((e.series i).z n) ((e.series i).bound n)
        X r).enlarge (Contact.fee_bound F T e.one n)).discount hc)).enlarge
        (Contact.rate_sum F T e.one d n)

theorem contact_run (v : ℝ) (e : Contact.Plan F L K t) (p : Contact.Setup F T u)
    (hc : 1 ≤ c) (hw : η.val < θ.val) (a : Wide) (n : ℕ) (w : Fiber F u r X) :
    (contact v e p hc hw r X).run a n w =
    ∑ i : Contact.Key F d, ((correction v p i.1 i.2 a ((e.series i).z n)
      ((e.series i).bound n) X r).discount hc).run w := tsum_fintype _

theorem correction_eval (v : ℝ) (p : Contact.Setup F T u) (b : Contact.End F) (j : Fin d)
    (a : Wide) (hq : ‖q‖ ≤ K) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((correction v p b j a q hq X r).run w) f =
      ∑' n : ℕ, ∑ m ∈ range w.val.1, if IsPoint w.val m then
        Contact.factor a T b n m (Contact.scalar b j q n) w *
          f (atPoint v m w,(Contact.result T b n m w).2) else 0 := by
  refine (Slice.evaluate (fun n => point v (p.layer b j a q hq X r n))
    (Contact.Setup.sum_fee F T K) w f).trans ?_
  refine tsum_congr fun n => (point_eval v _ w f).trans (sum_congr rfl fun m _ => ?_)
  rw [p.step_eval]
  split
  · rw [fixed_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
