module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Point

/-! The extra hypotheses needed for the intrinsic side hold along the sampled marked curve. The filter may be a sequence of physical representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ}
    {W : Values}

open Calibration.High (weight)
open Calibration.High.Interpret (Stamp)
open Acceleration.Support (Carrier)
variable {G : Frame κ} {a c u r : ℝ} {X : Finset Site}
open Filter
open scoped Topology

variable {o : F.Tables} {g : G.Tables} {η : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {t : ℝ} {ℓ : Filter ℝ}

structure Sample (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (T : Tuning κ) (t : ℝ) (ℓ : Filter ℝ) : Prop where
  fit : Fit F
  placement : Slot.Placement F (1/3)
  ample : Ample F T F.bound
  protect : G.protect = F.protect
  punctured : ℓ ≤ 𝓝[≠] 0
  eventually : ∀ᶠ h in ℓ, Symmetric F (Contact.raw F o η x (t+h))

theorem sample [Fintype κ] (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (hf : Fit F) (hp : Slot.Placement F (1/3)) (ht : Ample F T F.bound)
    (hG : G.protect = F.protect) (hℓ : ℓ ≤ 𝓝[≠] 0)
    {γ : ℝ} {h : Slot.Room G u η γ}
    (hr : ∀ᶠ t in ℓ, Nonempty (Stamp h a g (y t))) : Sample e T 0 ℓ := by
  refine ⟨hf,hp,ht,hG,hℓ,?_⟩
  filter_upwards [hr] with t h'
  rw [zero_add]
  exact from_stamp e hf hG h'.some

namespace Sample
variable (h : Sample e T t ℓ)
include h

theorem aligned : Aligned F G := ⟨e.period,e.long,h.protect⟩

theorem natural (u r : ℝ) (X : Finset Site) :
    ∀ᶠ z in ℓ, Diamond.Natural G u r X (Contact.raw F o η x (t+z)) :=
  h.eventually.mono fun _ hw => (h.aligned.transfer hw).local

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
