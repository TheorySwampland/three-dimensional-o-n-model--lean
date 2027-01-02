module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Prefix

/-! For a fixed finite prefix the ordinary layout norm pays the full price. No upper bound uniform in the cutoff or in the chosen chart is asserted. -/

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

include hμ in
theorem gross (hd : ∀ i, 0 < h i)
    (hb : Shield.Frontier.Letter.Activation.Route.Trace.Chart.Budget μ F n (Slot.scale G 0) θ η c) :
    ∃ C : ℝ, 0 < C ∧ Paid (μ := μ) (n := n) g hl hq pole hz o h θ c C η := by
  let E := (slots M₀ L).equivFin.symm
  let A := Anchor.layout g hl hq E
  refine ⟨A.cost η.val,A.cost_pos _,fun p => ?_⟩
  let y := fun i => p (E i).val
  let f := fun i => Slot.price F η.val (p i).val
  have he : ∏ i ∈ slots M₀ L, f i = ∏ i, f (E i).val := by
    rw [E.prod_comp (fun i => f i.val)]
    exact (prod_attach (slots M₀ L) f).symm
  have ha := A.ratio_le y g.protect g.small η.nonneg
  rw [abs_of_pos (A.ratio_pos y η.val),Support.Layout.ratio,
    div_le_iff₀ (prod_pos fun i _ => Slot.price_pos F η.val (y i).val)] at ha
  have hp := hμ.price hb pole hz (Anchor.graph g hl hq p)
  rw [Shield.Frontier.Letter.Activation.Route.Trace.Chart.factor,abs_pow,Shield.Frontier.Letter.Activation.Route.Trace.Chart.image,Precision.Circuit.Prune.Optic.unchanged] at hp
  refine (mul_le_mul_of_nonneg_left (Start.Global.Background.price_le μ o h (1/(n:ℝ)) θ _ hd)
    (pow_nonneg (abs_nonneg _) _)).trans (hp.trans (ha.trans_eq ?_))
  exact congrArg (A.cost η.val * ·) he.symm

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
