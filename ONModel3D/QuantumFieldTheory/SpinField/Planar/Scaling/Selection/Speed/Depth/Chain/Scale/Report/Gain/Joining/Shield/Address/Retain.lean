module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Mark

/-! Compare to the original operation against a test that forgets the new address whenever the original tag already covers the leg. -/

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

def Retags (v : ℝ) (P Q : Bare F u r X η θ B) : Prop :=
  ∀ (a : Wide) (j : ℕ) (w : Fiber F u r X) (f g : Table.Map (Site × Fiber F u r X)),
    (∀ i ∈ nodes w.val, ∀ z y, f (report F u v r X i,y) = g (z,y)) →
    N.eval _ (P.run a j w) f = N.eval _ (Q.run a j w) g

theorem Retags.add {P Q : Bare F u r X η θ B} {P' Q' : Bare F u r X η θ C}
    (hp : Retags v P Q) (hq : Retags v P' Q') : Retags v (P.add P') (Q.add Q') := by
  intro a j w f g he
  simp only [Bare.add,map_add,_root_.add_apply,hp a j w f g he,hq a j w f g he]

theorem point_mem (hm : IsPoint w m) : Contact.leg w m ∈ nodes w :=
  mem_nodes.mpr ⟨⟨m,hm.1⟩,(Room.slot_eq w ⟨m,hm.1⟩ 0).symm⟩

theorem mark_mem (hm : IsMark w m) : slot w m ∈ nodes w := by
  obtain ⟨j,hj⟩ := Room.slot_index hm
  exact mem_nodes.mpr ⟨j,hj.symm⟩

theorem retain_contact {d : ℕ} {L : Contact.Key F d → ℝ → Table.Map (Contact.Index d)}
    (v : ℝ) (e : Contact.Plan F L K t) (p : Contact.Setup F T u)
    (hc : 1 ≤ c) (hw : η.val < θ.val) (r : ℝ) (X : Finset Site) :
    Retags v (contact v e p hc hw r X) (e.bare p hc hw r X) := by
  intro a j w f g he
  change _ = N.eval _ ((e.rows p hc r X a j).run w) g
  simp only [contact_run,Contact.Plan.rows_run,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  let q := (e.series i).z j
  have hq : ‖q‖ ≤ K^(j+1) := (e.series i).bound j
  change N.eval _ ((correction v p i.1 i.2 a q hq X r).run w) (Row.testAt hc (Row.depth w) f) =
    N.eval _ ((p.correction i.1 i.2 a q hq X r).run w) (Row.testAt hc (Row.depth w) g)
  rw [correction_eval,p.correction_eval]
  refine tsum_congr fun n => sum_congr rfl fun m _ => ?_
  split
  · rename_i hm
    rw [Row.testAt_apply,Row.testAt_apply,atPoint,
      he _ (point_mem hm) (Contact.result T i.1 n m w).1 (Contact.result T i.1 n m w).2]
  rfl

theorem retain_drift {L : ℝ → ℝ} {s : NNReal}
    (v : ℝ) (F : Frame κ) (u r : ℝ) (X : Finset Site)
    (e : Transfer.VectorSeries.Series L K s t) (hw : η.val < θ.val) (hK : 1 ≤ K) :
    Retags v (drift v F u r X e hw hK) (Transfer.Drift.bare F u r X e hw hK) := by
  intro a j w f g he
  rw [drift_eval]
  change _ = N.eval _ ((Transfer.Drift.point F u r X (e.bound j)).row.run w) g
  rw [Transfer.Drift.point_eval,Transfer.Drift.sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split
  · rename_i hm
    rw [atPoint,he _ (point_mem hm)]
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
