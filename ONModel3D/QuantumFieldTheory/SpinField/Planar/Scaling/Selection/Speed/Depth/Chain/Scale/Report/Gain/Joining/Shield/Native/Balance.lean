module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Evaluation
import Mathlib.Tactic.Ring

/-! Apply the normalized spherical charge once to the combined measure. The scalar is the exact cost previously reserved on each complete array. -/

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

variable {c C}
    (hC : 0 < C) (hp : Paid (μ := μ) (n := n) g hl hq pole hz o h θ c C η)

local notation "ψ" => receiver g hl hq e pole hz hμ b
local notation "β" => discount g hl hq e pole hz hμ b o h θ c C η
local notation "hψ" => measurable_receiver g hl hq e hi pole hz hμ b
local notation "hβ" => measurable_discount g hl hq e hi pole hz hμ b o h θ c C η
local notation "h₁" => discount_bound g hl hq e pole hz hμ b o h θ hC hp

def send : N (Pack F u r M₀ e) →L[ℝ] N (Surface.State I Z₀ μ n) :=
  N.push ψ β hψ hβ zero_le_one h₁

theorem send_bound :
    ‖send g hl hq e hi pole hz hμ b o h θ hC hp‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

variable (T₁ : Table.Map (Surface.State I Z₀ μ n))
    (hT : ∀ x : Fiber F w 1 {0},
      V x.val = c ^ Flow.count x.val.2 *
        (fee o h θ (sphere pole hz hμ b x) * T₁ (sphere pole hz hμ b x)))

include hi hC hp hT in
theorem balance (p : Sample F u r) :
    V (Anchor.graph g hl hq p).val =
      (∏ i ∈ slots M₀ L, charge η p i) *
        (C • N.pull ψ β hψ hβ zero_le_one h₁ T₁) (coordinates e M₀ p) := by
  have he : (∏ i ∈ slots M₀ L, charge η (restore e (coordinates e M₀ p)) i) =
      ∏ i ∈ slots M₀ L, charge η p i := by
    refine prod_congr rfl fun i hx => ?_
    rw [charge,projected e hi p i hx,charge]
  have hs : 0 < C * ∏ i ∈ slots M₀ L, charge η p i :=
    mul_pos hC (prod_pos fun _ _ => Slot.price_pos ..)
  rw [← Table.eval_apply,map_smul,smul_eq_mul,Table.eval_apply,hT,N.pull_apply,discount,he,
    input_at g hl hq e hi,receiver_at g hl hq e hi,Shield.Frontier.Letter.Activation.Route.Trace.Chart.factor]
  rw [← mul_assoc _ C, mul_comm _ C,← mul_assoc (C * _),mul_div_cancel₀ _ hs.ne',mul_assoc]

include hi hC hp hT in
theorem receipt (hw : w ≤ 1) (hv : Stack.Matches F η v V)
    (z : Space F u r M₀) (x : View F u r) :
    Anchor.read g hl hq hw η v (update x (start M₀) z) =
      C * N.eval _ (send g hl hq e hi pole hz hμ b o h θ hC hp (N.product z (tuple e x))) T₁ := by
  have hm := Anchor.measured g hl hq hw η v
  rw [evaluate e hi (C • N.pull ψ β hψ hβ zero_le_one h₁ T₁) hm η
    (fun p => (Anchor.atomic g hl hq hw hv p).trans
      (balance g hl hq e hi pole hz hμ b o h θ hC hp T₁ hT p))]
  rw [map_smul,smul_eq_mul,send,N.eval_push]

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
