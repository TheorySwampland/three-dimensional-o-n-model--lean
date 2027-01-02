module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Subword

/-! Take the marginal only after restoring the original columns in the measured positions. Each unused coordinate stays at the unit graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber point unit slot toSlot)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide} {M ℓ n : ℕ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)

local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Acceleration.Support.Space F (r₀/2) r₀ {0}
local notation "W₀" => Fiber F (r₀/2) r₀ {0}

variable {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {o : F.Tables}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Acceleration.Support.Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}
    (ho : Joining.Precision.Probe.Direct θ hA o ℓ hs M O)

open Shield.Zoom (Columns)
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Record
open Recovery.Letter (Word)
open Translation (Tilt)
open Reference (entries)
open Precision.Chart (restrictWord restrictWord_eq observed_subword exposed)

local notation "V₀" => Flow.value F.cost F.period_pos o θ.width

variable {m : ℕ} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {I Z : Type}
    (T : Tilt (Word A m)) (c : Columns (Word A m) F u (Slot.scale F ℓ).val θ) (z : Z)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F
      (Flow.value F.cost F.period_pos o θ.width))
    {R : Reading (Label.State I Z F u (Slot.scale F ℓ).val T.zone)}

include ho hi in
theorem observe {τ : ℝ} (hX : T.zone ⊆ box M)
    (hR : ∀ a, Slot.price F θ.val a.2.val * R θ 0 a = V₀ a.2.val)
    (Q₀ : Word A m → E₀)
    (he : ∀ x : ↥(box M) → Word A m, O (fun i => Q₀ (x i)) = exposed T τ (box M) x)
    (hu : ∑ w, Q₀ w = point θ (unit F (r₀/2) r₀ {0}))
    (hc : ∀ y i w, O.toContinuousLinearMap y i (c.column w) = O.toContinuousLinearMap y i (Q₀ w)) :
    Observes T c z R T.zone (entries T.base T.zone) := by
  intro Y hY p
  let e := point θ (unit F (r₀/2) r₀ {0})
  have hp : put (X := box M) Y e (fun i => c.column (p (Y.equivFin.symm i))) =
      restrictWord c.column e p := by
    funext i
    simp only [put,restrictWord,Equiv.symm_apply_apply]
  change N.eval _ (c.source I z T.zone Y p)
    (N.pre Shield.Frontier.Letter.Activation.Route.Trace.forget
      Shield.Frontier.Letter.Activation.Route.Trace.measurable_forget (R θ 0)) = _
  rw [read ho c z hi hY hX p hR,hp,restrictWord_eq O c.column e p Q₀ hc,
    observed_subword O Q₀ e p hX he (hY.trans hX) hu,marginal_entries T hY]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
