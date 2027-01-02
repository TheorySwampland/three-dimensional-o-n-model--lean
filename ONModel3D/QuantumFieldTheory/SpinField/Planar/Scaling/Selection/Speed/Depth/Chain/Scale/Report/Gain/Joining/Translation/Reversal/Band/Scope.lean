module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Crops

/-! The finite-width marked program and every restriction agree on exactly the active chart. Its empty crop cannot start a spurious active history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace

open Shield.Frontier.Letter.Activation.Route.Trace
open Finset
open scoped Classical Topology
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
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Band.Input G T u r b a₀ θ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

theorem program_scope (hYX : Y ⊆ X) :
    Record.Scope (record (program A h hs hb hw R E hC hτ X))
      (low (trimmed_cost A h hs hb hw R E hC hτ hYX)) tracked tracked id Y := by
  apply scope
  · intro S
    exact settled_agree A h hs hb hw (R.measurable S none)
  intro S i z
  exact Band.Trace.agree hb (R.measurable S (some i)) (E z i).expansion hτ (E z i).law hw hC

theorem program_first (X : Finset Site) (z : Z) :
    Quiet (low (trimmed_cost A h hs hb hw R E hC hτ (empty_subset X))) (Route.Trace.start I z G u r X) := by
  intro a ha hd j
  have ho := settled_silent A h hs hb hw (R.measurable ∅ none) X
    a ha hd j (unit G u r X) rfl
  have hm (i : I) (v : Z) :=
    Band.Trace.silent_bulk hb (R.measurable ∅ (some i)) (E v i).expansion hτ (E v i).law hw hC
      a ha hd j (unit G u r X) rfl
  simp only [low,Route.Trace.run,trimmed,selected,Route.Trace.start,Label.start,Bare.visit,ho,hm,
    map_zero,sum_const_zero,add_zero]

def program_crops (X : Finset Site) (z : Z) :
    Record.Crops (record (program A h hs hb hw R E hC hτ X)) tracked (Route.Trace.start I z G u r X) where
  trim _ hy := low (trimmed_cost A h hs hb hw R E hC hτ hy)
  scope _ hy := program_scope A h hs hb hw R E hC hτ hy
  closed _ _ := low_closed _
  initial := empty_inter X
  vacant := rfl
  quiet := program_first A h hs hb hw R E hC hτ X z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace
end
