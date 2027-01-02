module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Cash

/-! Both terms of the first hit read the original table against the passive graph. The external observation remains arbitrary on the same retained support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}

variable {η : Wide} {B : ℝ} {m : Space F v r {i}} {d : N (Site × Fiber F u r X)}

def front (a θ : Wide) (w : Flow.Family) (i : Site)
    (f : Table.Map (Site × Fiber F u r X)) :=
  payment F u r i true a θ w (Shell.test f i)

theorem front_eval (n : Space F u r {i}) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ n (front a θ w i f) =
      Slot.price F a.val w * attach F u r i true θ n (Shell.test f i) (a,w) :=
  payment_eval _ _

theorem probe_value (z : Fiber F v r {i}) (t : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    Slot.price F a.val t.val * probe a χ f z t =
      Slot.price F χ.val z.val * payment F v r i false a χ t.val (Shell.test f i) z := by
  change Slot.price F a.val t.val * (Slot.price F χ.val z.val * N.slice z _ t) =
      Slot.price F χ.val z.val * (Slot.price F a.val t.val * N.slice (a,t.val) _ z)
  rw [cross_eval,mul_left_comm]

variable {c : ℝ} {V : Site → Values} {f : Table.Map (Site × Fiber F u r X)}
    (hf : ∀ p : Site × Fiber F u r X, Slot.price F a.val p.2.val * f p = Acceleration.Start.Transfer.amount c p.2.val * V p.1 p.2.val)

include hf in
theorem payment_shell (i : Site) (q : Flow.Family) (hq : Carrier F u r X q) :
    Slot.price F a.val q * Shell.test f i q = Acceleration.Start.Transfer.amount c q * V i q := by
  rw [Shell.test_eq f i hq]
  exact hf (i,⟨q,hq⟩)

include hf in
theorem front_value (ha : a.val ≤ θ.val) (hw : Carrier F u r X w) (hi : i ∈ X)
    (t : Fiber F u r {i}) :
    Slot.price F θ.val t.val * front a θ w i f t =
      Acceleration.Start.Transfer.amount c w * (Acceleration.Start.Transfer.amount c t.val * Cell.attach F w (V i) t.val) :=
  payment_front ha hw le_rfl hi _ (payment_shell hf i) t

include hf in
theorem probe_read (ha : a.val ≤ χ.val) (hv : v ≤ u) (hi : i ∈ X)
    (z : Fiber F v r {i}) (t : Fiber F u r X) :
    Slot.price F a.val t.val * probe a χ f z t =
      Acceleration.Start.Transfer.amount c t.val * (Acceleration.Start.Transfer.amount c z.val * Cell.attach F z.val (V i) t.val) := by
  rw [probe_value]
  exact payment_back ha t.property hv hi _ (payment_shell hf i) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
