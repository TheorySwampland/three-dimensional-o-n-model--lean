module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Kernel

/-! A contact edit keeps the graph inside the common chart and the two indices name the same supporting cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (cell cell_inside leg)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {hv : X ⊆ V} {hw : X ⊆ W}

open Acceleration.Start.Contact (Setup result factor)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)

variable {T : Tuning κ} {c t : ℝ} {l : ℕ}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}

theorem Overlap.discount (he : Overlap hv hw f g) (hc : 1 ≤ c) (n : ℕ) :
    Overlap hv hw (testAt hc n f) (testAt hc n g) := by
  intro z hz hx w
  rw [testAt_apply,testAt_apply,he z hz hx w]
  rfl

theorem Overlap.edit (he : Overlap hv hw f g) (p : Setup F T u) (b : Contact.End F)
    (hr : 0 < r) (cv : Collar u r X V) (cw : Collar u r X W)
    (n m : ℕ) (w : Fiber F u r X) (hm : IsPoint w.val m) :
    f (result T b n m (enlarge hv w)) = g (result T b n m (enlarge hw w)) := by
  obtain ⟨lv,ev,tv⟩ := p.support b n (enlarge hv w) hm w.property
  obtain ⟨lw,ew,_⟩ := p.support b n (enlarge hw w) hm w.property
  let y : Fiber F u r X := ⟨_,tv⟩
  have hy : (result T b n m (enlarge hw w)).2 = enlarge hw y :=
    Subtype.ext (ew.trans ev.symm)
  have hx : (result T b n m (enlarge hv w)).2 = enlarge hv y := Subtype.ext rfl
  have hl := leg_eq (of_fit p.fit).pos hr cv cw hv hw w hm
  exact (congrArg (fun z => f ((result T b n m (enlarge hv w)).1,z)) hx).trans
    ((he.at_site lv lw hl y).trans (congrArg
      (fun z => g ((result T b n m (enlarge hw w)).1,z)) hy.symm))

theorem Overlap.correction (he : Overlap hv hw f g) (p : Setup F T u) (b : Contact.End F)
    (hr : 0 < r) (cv : Collar u r X V) (cw : Collar u r X W)
    (i : Fin l) (a : Wide) (z : Table.Map (Contact.Index l)) (hz : ‖z‖ ≤ K)
    (w : Fiber F u r X) :
    N.eval _ ((p.correction b i a z hz V r).run (enlarge hv w)) f =
      N.eval _ ((p.correction b i a z hz W r).run (enlarge hw w)) g := by
  rw [p.correction_eval,p.correction_eval]
  refine tsum_congr fun n => sum_congr rfl fun m _ => ?_
  by_cases hm : IsPoint w.val m
  · have hm' : IsPoint (enlarge hv w).val m := hm
    have hm'' : IsPoint (enlarge hw w).val m := hm
    rw [ite_eq_left hm',ite_eq_left hm'',he.edit p b hr cv cw n m w hm,Contact.factor,Contact.factor,
      (p.support b n (enlarge hv w) hm w.property).2.1,
      (p.support b n (enlarge hw w) hm w.property).2.1]
    rfl
  have hm' : ¬IsPoint (enlarge hv w).val m := hm
  have hm'' : ¬IsPoint (enlarge hw w).val m := hm
  rw [ite_eq_right hm',ite_eq_right hm'']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
