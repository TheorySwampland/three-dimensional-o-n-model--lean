module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.NoRequest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Mass

/-! Bound the whole quiet history after one update by its previous mass and by the ordinary letters at the last observation alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Precision.Circuit.Exterior (Reading)
open Calibration.Parent (Length Entries)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Precision.Partition (Objects)
open Translation.Packet (packets empty_packet)
open Turn.Draw (Marked)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {κ B : Type} {F : Frame κ} {u v r H δ : ℝ} {m a j N : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {U V Y Z M : Finset Site}

set_option maxHeartbeats 1200000

variable [Fintype B] (C : Course F B m a u r H δ)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
local notation "w₀" => r*(1/2+δ)

open Turn
open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (retained pull)
open Precision.Circuit.Transmit (Scope target resize branch)
open Precision.Circuit.Board (available)
open Stress.Fixed.Construction.Mesh.Root

variable (hc : C.Covered A N)
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hj : j < N) {p : Marked}
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

variable (z : ↥L.nodes → B)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision (Activity)
open Precision.Raise (shrinkCost)
open Precision.Circuit.Roster (coreSites)
open Shield.Terminal
local notation "J" => zone m C.width
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)

def slotPrice := shrinkCost F C.η r * Activity.size C.W

theorem next_mass :
    mass (C.move hc D hj (p:=p) hp) =
      ∑ i : D.Label, ∑ v : ↥(options m (C.area (j+1) \ parents A j V) p),
        ∑ x : Words B (Prune.place J (V ∪ sites A j)
          (target m (parents A j V) p ∩ Join.required J A (j+1)) p v),
            Activity.size (Prune.resize (hc.scope D hj) hp v
              (I:=target m (parents A j V) p ∩ Join.required J A (j+1)) inter_subset_left
              C.scheme C.length (D.prior i) (C.d j) C.W C.pad (C.kernel j)
              C.base C.η J x (C.cost j)) :=
  C.sum_nextStock (A:=A) (p:=p) D subset_union_right (hc.scope D hj) hp
    (fun i => Activity.size ((C.move hc D hj (p:=p) hp).prior i))

theorem quiet_mass (e : ∀ i ∈ live A, i.val.1 ≤ j) :
    mass (C.move hc D hj (p := Draw.empty) (empty_packet ..)) ≤
      Decay.factor F C.η m (V ∪ sites A j).card * mass D *
        C.slotPrice ^ ((V ∪ sites A j) \ V).card := by
  let I := target m (parents A j V) Draw.empty ∩ Join.required J A (j+1)
  have he : V ∪ sites A j ∪ coreSites J I = V ∪ sites A j := by
    have h₀ : Join.required J A (j+1) = ∅ :=
      no_request J (fun i hi => Nat.lt_succ_of_le (e i hi))
    simp [I,h₀,coreSites]
  refine le_trans (le_of_eq (C.next_mass (p:=Draw.empty) hc D hj (empty_packet ..))) ?_
  rw [mass,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h₀ := Prune.empty_norm (hc.scope D hj) (empty_packet ..) (I := I)
    inter_subset_left C.scheme C.length (D.prior i) (C.d j) C.W C.pad
    (C.kernel j) C.base C.η (C.cost j) J
  rw [he] at h₀
  exact h₀

theorem quiet_after (e : ∀ i ∈ live A, i.val.1 < j)
    (hb : 2 ≤ W) (hη : C.η.val ≤ 1/10) (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1) :
    mass (C.move hc D hj (p := Draw.empty) (empty_packet ..)) ≤
      W^(2+V.card) * mass D := by
  have hx := C.quiet_mass hc D hj (fun i hi => (e i hi).le)
  rw [no_sites e,union_empty,show V \ V = ∅ from sdiff_self,card_empty,pow_zero,mul_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (Decay.factor_le hb hη hl le_rfl) (mass_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
