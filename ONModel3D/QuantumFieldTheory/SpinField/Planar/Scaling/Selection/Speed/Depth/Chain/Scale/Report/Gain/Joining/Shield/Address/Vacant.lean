module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Token

/-! The common program on the empty region vanishes, including at widths outside the estimation interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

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
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem Retags.vacant {B δ : ℝ} {P Q : Bare F u r ∅ a₀ θ B}
    (hp : Retags δ P Q) (a : Wide) (n : ℕ) (w : Fiber F u r ∅) :
    P.run a n w = 0 := by
  apply N.ext
  intro f
  have h₀ (i) (hi : i ∈ Flow.Mark.Tree.nodes w.val) : False := by
    obtain ⟨j,rfl⟩ := Flow.Mark.Tree.mem_nodes.mp hi
    obtain ⟨x,hx,_⟩ := w.property.2.2 j
    exact notMem_empty x hx
  refine (hp a n w f 0 (fun _ hi => (h₀ _ hi).elim)).trans ?_
  rw [map_zero,map_zero,_root_.zero_apply]

theorem empty (δ : ℝ) (hD : MeasurableSet D) (a : Wide) (j : ℕ) (w : Fiber G u r ∅) :
    (E A h hs hb hw δ hD ∅).run a j w = 0 := by
  have h₁ := (legs_retag A h hs hw δ ∅).vacant a j w
  have h₂ := (seam_retag A hw δ ∅).vacant a j w
  simp only [E,Bare.add,h₁,h₂,zero_add,add_zero]
  apply N.ext
  intro f
  change N.eval _ (Transfer.Bulk.run (A.stage.bulk.normal j) hb T
    (Transfer.Shell.adjust a₀ a) hD w) f = _
  rw [Transfer.Bulk.eval,map_zero,_root_.zero_apply]
  simp [Acceleration.Start.Local.region]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
