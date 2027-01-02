module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value

/-! Convert the screened join to the physical reading on the other graph. The marked compensation factors once for each piece. -/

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

theorem permit_front (F : Frame κ) (w z : Flow.Family) (V : Values) :
    permit F w z * V (blend true w z) = Cell.attach F w V z := by
  by_cases h : FreePair F.protect F.ratio.val w z
  · rw [permit,ite_eq_left h,one_mul,Cell.attach,ite_eq_left h.swap]; rfl
  have he : ¬ FreePair F.protect F.ratio.val z w := fun g => h g.swap
  rw [permit,ite_eq_right h,zero_mul,Cell.attach,ite_eq_right he]

theorem permit_back (F : Frame κ) (w z : Flow.Family) (V : Values) :
    permit F w z * V (blend false w z) = Cell.attach F z V w := by
  rw [permit,Cell.attach]
  split
  · rw [one_mul]; rfl
  rw [zero_mul]

def payment (F : Frame κ) (v r : ℝ) (i : Site) (first : Bool) (a χ : Wide)
    (w : Flow.Family) (f : Table.Map Flow.Family) :=
  Slot.price F a.val w • N.slice (a,w) (paste F v r i first χ f)

theorem payment_eval (m : Space F v r {i}) (f : Table.Map Flow.Family) :
    N.eval _ m (payment F v r i first a χ w f) =
      Slot.price F a.val w * attach F v r i first χ m f (a,w) := by
  rw [payment,map_smul,smul_eq_mul,attach_value]

theorem payment_front (ha : a.val ≤ χ.val) (hw : Carrier F u r X w)
    (hv : v ≤ u) (hi : i ∈ X) {c : ℝ} {V : Values} (f : Table.Map Flow.Family)
    (hf : ∀ q, Carrier F u r X q → Slot.price F a.val q * f q = Acceleration.Start.Transfer.amount c q * V q)
    (z : Fiber F v r {i}) :
    Slot.price F χ.val z.val * payment F v r i true a χ w f z =
      Acceleration.Start.Transfer.amount c w * (Acceleration.Start.Transfer.amount c z.val * Cell.attach F w V z.val) := by
  refine (paste_exact (F := F) (w := w) (first := true) ha f z).trans ?_
  rw [← permit_front]
  by_cases h : FreePair F.protect F.ratio.val w z.val
  · rw [hf _ (carrier_blend hw (z.property.enlarge hv (Finset.singleton_subset_iff.mpr hi)) h)]
    change permit F w z.val * (Acceleration.Start.Transfer.amount c (Flow.join z.val w) * _) = _
    rw [amount_join]
    ring
  rw [permit,ite_eq_right h,zero_mul,zero_mul,mul_zero,mul_zero]

theorem payment_back (ha : a.val ≤ χ.val) (hw : Carrier F u r X w)
    (hv : v ≤ u) (hi : i ∈ X) {c : ℝ} {V : Values} (f : Table.Map Flow.Family)
    (hf : ∀ q, Carrier F u r X q → Slot.price F a.val q * f q = Acceleration.Start.Transfer.amount c q * V q)
    (z : Fiber F v r {i}) :
    Slot.price F χ.val z.val * payment F v r i false a χ w f z =
      Acceleration.Start.Transfer.amount c w * (Acceleration.Start.Transfer.amount c z.val * Cell.attach F z.val V w) := by
  refine (paste_exact (F := F) (w := w) (first := false) ha f z).trans ?_
  rw [← permit_back]
  by_cases h : FreePair F.protect F.ratio.val w z.val
  · rw [hf _ (carrier_blend hw (z.property.enlarge hv (Finset.singleton_subset_iff.mpr hi)) h)]
    change permit F w z.val * (Acceleration.Start.Transfer.amount c (Flow.join w z.val) * _) = _
    rw [amount_join]
    ring
  rw [permit,ite_eq_right h,zero_mul,zero_mul,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
