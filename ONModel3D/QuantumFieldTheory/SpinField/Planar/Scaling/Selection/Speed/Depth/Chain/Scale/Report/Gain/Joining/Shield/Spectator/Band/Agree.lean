module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Join

/-! The charged action of an attached letter is natural on every ambient support containing its site. Compatibility is required only on that same support. -/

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

theorem attach_agree (m : Space F v r {i}) (hw : Carrier F u r X w)
    (hv : v ≤ u) (hi : i ∈ X)
    (hh : a = a' ∨ (a.val ≤ χ.val ∧ a'.val ≤ χ.val))
    (f g : Table.Map Flow.Family)
    (he : ∀ t, Carrier F u r X t → Slot.price F a.val t * f t = Slot.price F a'.val t * g t) :
    Slot.price F a.val w * attach F v r i first χ m f (a,w) =
    Slot.price F a'.val w * attach F v r i first χ m g (a',w) := by
  rw [attach_value,attach_value,← smul_eq_mul,← smul_eq_mul,← map_smul (N.eval _ m),← map_smul (N.eval _ m)]
  refine congrArg (N.eval _ m) (Table.ext fun z => ?_)
  change Slot.price F a.val w * N.slice (a,w) _ z =
    Slot.price F a'.val w * N.slice (a',w) _ z
  rw [paste_at,paste_at]
  exact fraction_agree hw (z.property.enlarge hv (Finset.singleton_subset_iff.mpr hi)) hh he

theorem attach_physical (ha : a.val ≤ χ.val) (m : Space F v r {i})
    (f : Table.Map Flow.Family) (d : Table.Map (Fiber F v r {i}))
    (he : ∀ z : Fiber F v r {i}, Slot.price F χ.val z.val * d z =
      permit F w z.val * (Slot.price F a.val (blend first w z.val) * f (blend first w z.val))) :
    Slot.price F a.val w * attach F v r i first χ m f (a,w) = N.eval _ m d := by
  rw [attach_value,← smul_eq_mul,← map_smul]
  refine congrArg (N.eval _ m) (Table.ext fun z => ?_)
  change Slot.price F a.val w * N.slice (a,w) _ z = _
  rw [paste_at,fraction_exact ha,← mul_div_assoc,← he,
    mul_div_cancel_left₀ _ (Slot.price_pos ..).ne']

theorem paste_exact (ha : a.val ≤ χ.val)
    (f : Table.Map Flow.Family) (z : Fiber F v r {i}) :
    Slot.price F χ.val z.val *
      (Slot.price F a.val w * N.slice (a,w) (paste F v r i first χ f) z) =
      permit F w z.val * (Slot.price F a.val (blend first w z.val) * f (blend first w z.val)) := by
  rw [paste_at,fraction_exact ha,← mul_div_assoc,mul_div_cancel₀ _ (Slot.price_pos ..).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
