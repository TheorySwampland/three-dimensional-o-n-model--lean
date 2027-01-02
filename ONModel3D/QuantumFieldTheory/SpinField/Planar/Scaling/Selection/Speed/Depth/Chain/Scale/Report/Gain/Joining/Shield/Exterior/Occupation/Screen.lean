module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Split

/-! At every smaller address set the marked large-domain kernel agrees with the true restricted kernel after suppressing new addresses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {δ : ℝ}
    {U A : Finset Site} {D : Program F u r η θ B}
    {f : Table.Map (Fiber F u r V)}

theorem mask_match (hf : Fit F) (hr : 0 < r) (hd : u + δ ≤ r)
    (hx : X ⊆ V) (ht : Stack.Symmetric a f) :
    Component.Match δ a Component.emptyGraph 1
      (untag (within hx f)) (mask (V \ X) f) := by
  have hs := Component.Side.same F u r X
  refine ⟨⟨hx,hs.remote,hs.legal⟩,mask_symmetric _ ht,?_,?_⟩
  · intro i hi
    exact mask_link hx i i (fun h => (mem_sdiff.mp h).2 hi) ht
  intro w hw i hi
  refine mask_link hx _ _ ?_ ht
  rcases Component.Address.active hf hr hd hx hw hi with ⟨_,h,_⟩ | ⟨h,_⟩
  · exact fun hn => (mem_sdiff.mp hn).2 h
  exact fun hn => h (mem_sdiff.mp hn).1

def Screened (D : Program F u r η θ B) : Prop :=
  ∀ {X V : Finset Site} (hx : X ⊆ V) {a : Wide}, η.val ≤ a.val →
    ∀ (m : ℕ) (f : Table.Map (Fiber F u r V)), Stack.Symmetric a f →
    ∀ w : Fiber F u r X,
      N.eval _ ((D V).run a m (enlarge hx w)) (mask (V \ X) f) =
        N.eval _ ((plain (D X)).run a m w) (within hx f)

theorem within_trans (hx : X ⊆ U) (hu : U ⊆ V) :
    within hx (within hu f) = within (hx.trans hu) f := by
  refine Table.ext fun w => ?_
  rw [within_at,within_at,within_at]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
