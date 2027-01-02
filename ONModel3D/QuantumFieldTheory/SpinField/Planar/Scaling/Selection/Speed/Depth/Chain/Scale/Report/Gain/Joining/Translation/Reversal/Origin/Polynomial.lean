module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.StampSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity

/-! Cut the initial polynomial of a prescribed word. Its idle term is the actual ordered product at the same width, and only sites selected from the inside can carry a stamp. -/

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

variable {T : Finset Site} {A E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Start.Source F v (scale F ℓ).val η E)
    (J : Site → A → E →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : A → Slot.Mass F u) (x : ↥T → A)

open Shield.Frontier.Letter.Activation.Record (labelledSource)
open Translation.Reversal.Passive (Accord)

variable (h : RoomFor (Subtype.val (scale F ℓ)) v
    (Subtype.val (scale F ℓ)*u) v X (T \ X) T)

theorem polynomial_cut (k : ℕ) (e : Fin k → E) :
    Accord h η
      (polynomial S J (placed g η U) (subword h.fst x) k e)
      (Precision.Raise.idle g η l.small l.lattice U (T \ X) (outsideWord sdiff_subset x))
      (polynomial S J (placed g η U) x k e) := by
  let a (z : ↥(X.powersetCard k)) :=
    assigned S J (placed g η U) (mem_powersetCard.mp z.property).1
      (mem_powersetCard.mp z.property).2 (subword h.fst x) e
  let b (z : ↥(T.powersetCard k)) :=
    assigned S J (placed g η U) (mem_powersetCard.mp z.property).1
      (mem_powersetCard.mp z.property).2 x e
  rw [polynomial,polynomial,_root_.sum_apply,_root_.sum_apply]
  refine stamp_sum (h := h) a b _ fun Z => ?_
  exact narrow_assignment g l S J U x h (mem_powersetCard.mp Z.property).1
    (mem_powersetCard.mp Z.property).2 e

theorem labelled_cut
    (W : Site → A → Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (t : ℝ) (e : E) (k : ℕ) :
    Accord h η
      (labelledSource S e J W (placed g η U) t (subword h.fst x) k)
      (Precision.Raise.idle g η l.small l.lattice U (T \ X) (outsideWord sdiff_subset x))
      (labelledSource S e J W (placed g η U) t x k) :=
  polynomial_cut g l (augment S) (augmented J W (placed g η U) t) U x h k (fun _ => (1,t⁻¹ • e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
