module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Natural

/-! The address is independent of width, so every signed term intertwines the actual price change. -/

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

theorem paid_balance {a b : Wide} {f g : Table.Map (Site × Fiber F u r X)}
    (h : ∀ y, Slot.price F a.val y.2.val * f y = Slot.price F b.val y.2.val * g y)
    (x : Site) (w : Flow.Family) : paid a f x w = paid b g x w := by
  rw [paid,paid]
  split
  · exact h (x,⟨w,‹_›⟩)
  rfl

theorem natural_contact {d : ℕ} {L : Contact.Key F d → ℝ → Table.Map (Contact.Index d)}
    (v : ℝ) (e : Contact.Plan F L K t) (p : Contact.Setup F T u)
    (hc : 1 ≤ c) (hw : η.val < θ.val) (r : ℝ) (X : Finset Site) :
    (contact v e p hc hw r X).Natural := by
  refine Transfer.natural _ ?_
  intro a b _ _ n w f g he
  simp only [contact_run,map_sum,_root_.sum_apply,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  refine (charge_sum v p ((e.series j).bound n) hc a j.1 j.2 w f).unique
    ((charge_sum v p ((e.series j).bound n) hc b j.1 j.2 w g).congr_fun fun m => ?_)
  exact sum_congr rfl fun i _ => by rw [charge,charge,paid_balance he]

theorem natural_drift {L : ℝ → ℝ} {s : NNReal}
    (v : ℝ) (F : Frame κ) (u r : ℝ) (X : Finset Site)
    (e : Transfer.VectorSeries.Series L K s t) (hw : η.val < θ.val) (hK : 1 ≤ K) :
    (drift v F u r X e hw hK).Natural := by
  refine Transfer.natural _ ?_
  intro a b _ _ n w f g he
  rw [drift_eval,drift_eval,mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split
  · rw [mul_left_comm (Slot.price F a.val _),mul_left_comm (Slot.price F b.val _)]
    exact congrArg (e.z n * ·) (he (atPoint v m w,w))
  rw [mul_zero,mul_zero]

theorem natural_shell {E : ℝ → Transfer.Shell.Operator} {s : NNReal}
    (v : ℝ) (e : Transfer.Shell.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Transfer.Shell.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (X : Finset Site) :
    (shell v e hs h hw hK X).Natural := by
  refine Transfer.natural _ ?_
  intro a b ha hb n w f g he
  rw [shell_eval,shell_eval,Transfer.Shell.adjust,ite_eq_left ha,
    Transfer.Shell.adjust,ite_eq_left hb,mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split
  · exact (Transfer.Shell.law_coeff e hs h n).agree w.property ‹_› ha hb _ _
      (Transfer.Shell.test_balance he (atPoint v m w))
  rw [mul_zero,mul_zero]

theorem natural_seam {E : ℝ → Seam.Operator} {s : NNReal}
    (v : ℝ) (e : Seam.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Seam.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (X : Finset Site) :
    (seam v e hs h hw hK X).Natural := by
  refine Transfer.natural _ ?_
  intro a b ha hb n w f g he
  rw [seam_eval,seam_eval,Transfer.Shell.adjust,ite_eq_left ha,
    Transfer.Shell.adjust,ite_eq_left hb,mul_sum,mul_sum]
  exact sum_congr rfl fun m hm =>
    (Seam.law_coeff e hs h n).agree w.property (Room.mem_markSet.mp hm) ha hb _ _
      (Transfer.Shell.test_balance he (atMark v m w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
