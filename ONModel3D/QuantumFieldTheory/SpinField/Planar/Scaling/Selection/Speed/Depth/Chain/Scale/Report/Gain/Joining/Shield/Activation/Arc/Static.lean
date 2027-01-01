module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body

/-! Anchor the generated signal at the physical value at zero. The reverse variable is kept independent of this fixed center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a b : Wide} {B K r u : ℝ} {X : Finset Site}
    (D : Route.Body I Z F u r X η θ B K)
    (f : Table.Map (Label.State I Z F u r X))
    {T : Wide → ℝ → Table.Map (Label.State I Z F u r X)}
    (ha : η.val < a.val) (hθ : a.val < θ.val)
    (hb : a.val ≤ b.val) (hc : b.val ≤ θ.val)

theorem signal_initial (hb : η.val ≤ b.val)
    (he : ∀ w, Slot.price F η.val w.2.val * f w =
      Slot.price F b.val w.2.val * T b 0 w) :
    D.signal f b 0 = T b 0 := by
  rw [Route.Body.signal,evolution,jet]
  refine Table.ext fun w => ?_
  apply mul_left_cancel₀ (Slot.price_pos F b.val w.2.val).ne'
  exact (D.record.seed_price f b hb w).trans (he w)

include hb hc in
theorem signal_coeff (h : Motion (D.record.tighten ha hθ) T 0)
    (he : ∀ w, Slot.price F η.val w.2.val * f w =
      Slot.price F b.val w.2.val * T b 0 w) (m : ℕ) :
    D.signal f b m = coeff 0 (T b) m :=
  h.identify (D.record.generated ha hθ _ D.natural (D.record.seed_matches f)).2
    hb hc (signal_initial D f (ha.le.trans hb) he) m

include hb hc in
theorem signal_unit (h : Motion (D.record.tighten ha hθ) T 0)
    (he : ∀ w, Slot.price F η.val w.2.val * f w =
      Slot.price F b.val w.2.val * T b 0 w)
    {w : Label.State I Z F u r X} (hu : ∀ᶠ s in 𝓝 (0:ℝ), Real.exp b.val * T b s w = 1)
    (t : ℝ) :
    series (D.signal f) b (vacuum b w) t = 1 :=
  h.unit (D.record.generated ha hθ _ D.natural (D.record.seed_matches f)).2
    hb hc (signal_initial D f (ha.le.trans hb) he) (by simpa only [zero_add] using hu) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
