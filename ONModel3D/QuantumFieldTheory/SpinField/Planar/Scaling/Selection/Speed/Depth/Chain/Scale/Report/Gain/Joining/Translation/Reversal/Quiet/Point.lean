module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Ignore

/-! An actual point replacement lies in the support already occupied by its old leg. No choice of a neighboring address can change its reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark valid)
open scoped Classical
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}
open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (Setup result)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)
variable {hv : X ⊆ V} {hw : X ⊆ W}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}
    {T : Tuning κ} {c t : ℝ} {l : ℕ}

theorem Ignore.edit (he : Ignore hv hw f g) (p : Setup F T u) (b : Contact.End F)
    (n m : ℕ) (w : Fiber F u r X) (hm : IsPoint w.val m) :
    f (result T b n m (enlarge hv w)) = g (result T b n m (enlarge hw w)) := by
  obtain ⟨_,ev,tv⟩ := p.support b n (enlarge hv w) hm w.property
  obtain ⟨_,ew,_⟩ := p.support b n (enlarge hw w) hm w.property
  let y : Fiber F u r X := ⟨_,tv⟩
  have hy : (result T b n m (enlarge hw w)).2 = enlarge hw y :=
    Subtype.ext (ew.trans ev.symm)
  have hx : (result T b n m (enlarge hv w)).2 = enlarge hv y := Subtype.ext rfl
  exact (congrArg (fun z => f ((result T b n m (enlarge hv w)).1,z)) hx).trans
    ((he _ _ y).trans (congrArg (fun z => g ((result T b n m (enlarge hw w)).1,z)) hy.symm))

theorem Ignore.correction (he : Ignore hv hw f g) (p : Setup F T u) (b : Contact.End F)
    (i : Fin l) (a : Wide) (z : Table.Map (Contact.Index l)) (hz : ‖z‖ ≤ K)
    (w : Fiber F u r X) :
    N.eval _ ((p.correction b i a z hz V r).run (enlarge hv w)) f =
      N.eval _ ((p.correction b i a z hz W r).run (enlarge hw w)) g := by
  rw [p.correction_eval,p.correction_eval]
  refine tsum_congr fun n => sum_congr rfl fun m _ => ?_
  by_cases hm : IsPoint w.val m
  · have hm' : IsPoint (enlarge hv w).val m := hm
    have hm'' : IsPoint (enlarge hw w).val m := hm
    rw [ite_eq_left hm',ite_eq_left hm'',he.edit p b n m w hm,Contact.factor,Contact.factor,
      (p.support b n (enlarge hv w) hm w.property).2.1,
      (p.support b n (enlarge hw w) hm w.property).2.1]
    rfl
  have hm' : ¬IsPoint (enlarge hv w).val m := hm
  have hm'' : ¬IsPoint (enlarge hw w).val m := hm
  rw [ite_eq_right hm',ite_eq_right hm'']

theorem retain_contact {L : Contact.Key F l → ℝ → Table.Map (Contact.Index l)}
    (e : Contact.Plan F L K t) (p : Setup F T u) (hc : 1 ≤ c) (hθ : η.val < θ.val) :
    Retains hv hw (e.bare p hc hθ r V) (e.bare p hc hθ r W) := by
  intro a j w f g he
  change N.eval _ ((e.rows p hc r V a j).run (enlarge hv w)) f =
    N.eval _ ((e.rows p hc r W a j).run (enlarge hw w)) g
  simp only [Contact.Plan.rows_run,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  exact (he.discount hc (depth w)).correction p i.1 i.2 a
    ((e.series i).z j) ((e.series i).bound j) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
