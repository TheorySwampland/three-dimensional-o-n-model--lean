module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Receiver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Price

/-! The cloud and the slot weights are fixed before integrating. Their quotient is measurable and bounded by one at the exact paid cost. -/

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

def fee (y : Surface.State I Z₀ μ n) : ℝ :=
  Start.Global.Background.price μ o h (1/(n:ℝ)) θ y.2.val

theorem measurable_fee :
    Measurable (fee (I := I) (Z₀ := Z₀) (μ := μ) (n := n) o h θ) :=
  (Start.Global.Background.measurable_price μ o h (1/(n:ℝ)) θ).comp (measurable_subtypeVal.comp measurable_snd)

def discount (η : Wide) (y : Pack F u r M₀ e) : ℝ :=
  Shield.Frontier.Letter.Activation.Route.Trace.Chart.factor c (input g hl hq e y).val * fee o h θ (receiver g hl hq e pole hz hμ b y) /
    (C * ∏ i ∈ slots M₀ L, charge η (restore e y) i)

include hi in
theorem measurable_discount (η : Wide) :
    Measurable (discount g hl hq e pole hz hμ b o h θ c C η) := by
  refine Measurable.div (Measurable.mul
    ((Shield.Frontier.Letter.Activation.Route.Trace.Chart.measurable_factor c).comp (measurable_subtypeVal.comp (measurable_input g hl hq e hi)))
    ((measurable_fee o h θ).comp (measurable_receiver g hl hq e hi pole hz hμ b)))
    (measurable_const.mul ?_)
  exact Finset.measurable_fun_prod _ fun i hx =>
    (Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp (measurable_at e hi i hx))

def Paid (η : Wide) : Prop :=
  ∀ p : Sample F u r, |c| ^ Flow.count (Anchor.graph g hl hq p).val.2 *
    Start.Global.Background.price μ o h (1/(n:ℝ)) θ (Graph.single pole hz (Anchor.graph g hl hq p).val) ≤
      C * ∏ i ∈ slots M₀ L, Slot.price F η.val (p i).val

variable {c C}
    (hC : 0 < C) (hp : Paid (μ := μ) (n := n) g hl hq pole hz o h θ c C η)

omit [Fintype α] in
include hC hp in
theorem discount_bound (y : Pack F u r M₀ e) :
    |discount g hl hq e pole hz hμ b o h θ c C η y| ≤ 1 := by
  have hh : 0 < C * ∏ i ∈ slots M₀ L, charge η (restore e y) i :=
    mul_pos hC (prod_pos fun _ _ => Slot.price_pos ..)
  rw [discount,abs_div,abs_of_pos hh,div_le_one hh,abs_mul,Shield.Frontier.Letter.Activation.Route.Trace.Chart.factor,abs_pow,
    fee,abs_of_pos (Start.Global.Background.price_pos ..)]
  exact hp (restore e y)

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
