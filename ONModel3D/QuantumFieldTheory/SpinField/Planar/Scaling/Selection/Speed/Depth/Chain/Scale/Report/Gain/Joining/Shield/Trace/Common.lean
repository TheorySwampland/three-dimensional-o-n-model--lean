module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restriction

/-! Narrow both records to the same inverse-activation interval without changing their chart embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow

theorem Scope.tighten {κ W V : Type} [MeasurableSpace W] [MeasurableSpace V] {F : Frame κ}
    {η θ a : Wide} {B C : ℝ} {X Y Z : Finset Site}
    {D : Record F W η θ B X} {E : Record F V η θ C Z}
    {sites : W → Finset Site} {whereAt : V → Finset Site} {φ : V → W}
    (h : Scope D E sites whereAt φ Y) (ha : η.val < a.val) (hb : a.val < θ.val) :
    Scope (D.tighten ha hb) (E.tighten ha hb) sites whereAt φ Y where
  measurable := h.measurable
  graph := h.graph
  position := h.position
  outside _ hc := h.outside _ (ha.le.trans hc)
  run _ hc := h.run _ (ha.le.trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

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

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
    (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)
    (hv : X ⊆ V) (hy : X ⊆ Y) (cv : Collar u r X V) (cy : Collar u r X Y)

include cv cy in
theorem common {a : Wide} (ha : a₀.val < a.val) (hb' : a.val < θ.val) :
    Activation.Record.Scope ((record (full A h hs hb hw R E hC hτ V)).tighten ha hb')
      ((shrink (full A h hs hb hw R E hC hτ Y) hy).tighten ha hb')
      tracked tracked (nest hv) X :=
  (compatible A h hs hb hw R E hC hτ hv hy cv cy).tighten ha hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
