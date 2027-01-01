module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Projection

/-! The true clipped record bounds an activated coefficient using only the set actually visited. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)

theorem scoped_run (hYX : Y ⊆ X) :
    Record.Scope (record (full A h hs hb hw R E hC hτ X))
      (low (cheap A h hs hb hw R E hC hτ hYX)) tracked tracked id Y := by
  apply scope
  · intro S
    exact full_agree A h hs hb hw (R.measurable S none)
  intro S i z
  exact agree hb (R.measurable S (some i)) (E z i).expansion hτ (E z i).law hw hC

theorem fee_bound (hYX : Y ⊆ X)
    {x₀ y₀ : ℕ → N (State I Z G u r X)}
    (he : ∀ l, Record.Equivalent tracked Y id measurable_id (x₀ l) (y₀ l))
    {D₀ : ℝ} (hD : 1 ≤ D₀) (hy : ∀ i, ‖y₀ i‖ ≤ D₀^(Y.card+i))
    {n : ℕ} (hn : Y.card ≤ n) :
    ‖(record (full A h hs hb hw R E hC hτ X)).activation x₀ tracked measurable_tracked Y n‖ ≤
      ((record (full A h hs hb hw R E hC hτ X)).majorant D₀ ^ 2)^n :=
  (scoped_run A h hs hb hw R E hC hτ hYX).bound he (closed _) (low_closed _)
    measurable_tracked measurable_tracked hD hy hn

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
