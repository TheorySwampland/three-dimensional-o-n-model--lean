module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Issue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Circuit

/-! The measured strong experiment equals the compensated spherical reading on the same true stamp and signed tensor, including the marked initial graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N₀ : ℕ} {L : Finset SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace Collection

open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Precision.Circuit.Prune.Optic (Fits)
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Record.Arc

variable {G : Frame κ} {I Z₀ : Type} {μ : Model G} {w : ℝ} {q : Sphere}
    (hl : Location m j u r (slots M₀ L) M)
    (hq : Anchor.Room F m j u r (slots M₀ L) q w) (e : Fin L.card ≃ ↥L)
    (hi : start M₀ ∉ L) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (hμ : Fits μ F w n) (b : Label I Z₀)

variable {α : Type} [Fintype α] (o : α → Atlas.Space) (h : α → ℝ)
    (θ : Wide) (c C : ℝ)
open Calibration.High.Interpret (Stamp)
variable [Fintype κ]
    {t₀ : F.Tables} {u₀ γ : ℝ} {v₀ : Table.Map F.Tone} {r₀ : Slot.Room F u₀ η γ}
    {c} (p : Stamp r₀ c t₀ v₀)
    {t₁ : G.Tables} {ξ : Wide} {t : Grade.Gain G t₁}
    {Y : ℝ → Table.Map G.Tone} {D₀ : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ₀ : ℝ → ℝ} {Δ A K R x : ℝ} {b₀ : Mark.Book κ}
    (E : Surface.Extension.Input t ξ Y D₀ δ₀ Δ R)
    (z : Grade.Raw t b₀ ξ K A Δ)
    (hz₀ : Surface.Extension.Fits Y D₀ δ₀ x z) (hx : |x| < R)
    (hb : p.b = b₀) (hL : p.L = z.L) (hD : p.D = z.D) (hG : Fit G)
    (T₁ : Table.Map (Surface.State I Z₀ μ n))
    (hT : ∀ y, fee o h θ y * T₁ y = Surface.Extension.read x (E.value b₀ μ y.2.val))

variable {C}
    (hC : 0 < C) (hp : Paid (μ := μ) (n := n) g hl hq pole hz o h θ c C η)

include hi hC hp hz₀ hx hb hL hD hG hT in
theorem readout (hw : w ≤ 1)
    (hv : Stack.Matches F η v (Flow.value F.cost F.period_pos (F.put t₀ η.width v₀) η.width))
    (hj : j ≤ N₀) (y : Space F u r M₀) (p₀ : View F u r) :
    experiment g η N₀ v y L p₀ =
      C * N.eval _ (send g hl hq e hi pole hz hμ b o h θ hC hp (N.product y (tuple e p₀))) T₁ := by
  have hs : Mark.Similar p.L := by
    rw [hL]
    exact Grade.Raw.law_similar z.exchangeable z.conformal
  rw [experiment,Anchor.rescale g hl hq hw hv (Calibration.Gap.invariant p hs) hj]
  exact receipt g hl hq e hi pole hz hμ b o h θ hC hp T₁
    (issue pole hz hμ b o h θ p E z hz₀ hx hb hL hD hG T₁ hT) hw hv y p₀

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
