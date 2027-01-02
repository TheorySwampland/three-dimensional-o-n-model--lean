module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Render
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move

/-! Convert a check on the exact letter slots to equality against every symmetric test. The tested map places a letter at its true microscopic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

theorem compare {g : Cluster.Scheme F u r H δ m n}
    {a b : Input F u (r*(1/2+δ)) r B → Space F v r X}
    {S : Finset Port} {f : Item → Item}
    (ha : Rendered g η f S a) (hb : Rendered g η f S b)
    (x : Input F u (r*(1/2+δ)) r B) : Same η (a x) (b x) := by
  refine same η fun T ht hT => ?_
  refine Action.compare η ha.uses hb.uses ht ht ?_ x
  intro z
  obtain ⟨p,hp,he⟩ := ha.points z
  obtain ⟨q,hq,hg⟩ := hb.points z
  change T (a (Action.inject η z)) = T (b (Action.inject η z))
  rw [hp,hq]
  exact hT p q (he.trans hg.symm)

theorem tested_shrink (ℓ : ℕ) (hu : u < 1/2) (hp : 1 ≤ F.protect) (η : Wide)
    {T : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ}
    (hT : Tested T) :
    Tested (T.comp (Shrink.push ℓ hu hp η)) := by
  obtain ⟨f,hf⟩ := hT
  exact ⟨N.pull (Shrink.graph ℓ hu) (Shrink.ratio ℓ hu η) (Shrink.measurable_graph ℓ hu)
    (Shrink.measurable_ratio ℓ hu η) (Lag.priceFactor_pos F η ℓ).le
    (Shrink.ratio_bound ℓ hu hp η) f,fun _ => hf _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
