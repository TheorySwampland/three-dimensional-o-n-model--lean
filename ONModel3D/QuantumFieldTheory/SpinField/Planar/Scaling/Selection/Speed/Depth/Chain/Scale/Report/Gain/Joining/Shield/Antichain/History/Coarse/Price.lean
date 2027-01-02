module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Unchanged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Mass

/-! Apply the packet price to each actual label in the history. No request survives above the last live level. -/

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

open Acceleration.Register (size)
open Real (exp log)
open Translation.Packet (mem_packets)
open Coarse (enlarged weighted)
open Join (Linked)
local notation "X₀" => Join.held A j V
local notation "Y₀" => target m (parents A j V) p
local notation "I₀" => Join.requested (zone m C.width) A (j+1) (target m (parents A j V) p)
local notation "s₀" => size (Sigma.fst p)
local notation "D₁" => Course.move C hc D hj (p:=p) hp
variable {k₁ : ℝ}

def Funded (A : Finset L.Index) (N : ℕ) (k₁ : ℝ) :=
  ∀ j, j < N → ∀ {V : Finset Site} {p : Marked},
    ∀ hp : p.1 ∈ packets H (Board.available H (C.area j) V),
      Prune.Covered (A:=C.area (j+1)) (M:=parents A j V) hp (C.d j)
        C.pad (C.kernel j) C.base (C.cost j) (k₁+Toll.toll m (32*j) p)
        (zone m C.width) (V ∪ sites A j)
        (target m (parents A j V) p ∩ Join.required (zone m C.width) A (j+1))

variable (hb : 2 ≤ (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)) (he : C.η.val ≤ 1/10)
    (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1)
    (hk : 4*log (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ) ≤ k₁) (hf : C.Funded A N k₁)

include hb he hl hf in
theorem priced_mass (e : ∀ x ∈ live A, x.val.1 ≤ j) :
    mass D₁ ≤ W^(2+((X₀).card+s₀)) * mass D *
      (max 1 C.slotPrice)^((X₀) \ V).card *
        exp (-(k₁+Toll.toll m (32*j) p) * (s₀:ℝ)) := by
  have h₀ : I₀ = ∅ := by
    unfold Join.requested
    rw [no_request J (fun i hi => Nat.lt_succ_of_le (e i hi)),inter_empty]
  refine le_trans (le_of_eq (C.next_mass (p:=p) hc D hj hp)) ?_
  rw [mass,mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  exact Prune.bare_bound (hc.scope D hj) hp (I:=I₀) inter_subset_left
    C.scheme C.length (D.prior i) (C.d j) C.W C.pad (C.kernel j) C.base C.η (C.cost j)
    hb he hl h₀ (hf j hj (p:=p) hp)

include hb he hl hk hf in
theorem weighed_mass (e : ∀ x ∈ live A, x.val.1 ≤ j) (h : Linked H {0} U)
    (hv : X₀ ⊆ U) {i d : ℕ} (hi : 26 ≤ i ∨ 52 ≤ U.card)
    (hd : d = 0 ∨ d = 32*j ∧ p.1.Nonempty) :
    W^d * weighted m (enlarged m U p) (mass D₁) ≤
      W^i * weighted m U (mass D) * (max 1 C.slotPrice)^((X₀) \ V).card :=
  Coarse.charged C.scheme.geometry h hv (mem_packets.mp hp).2 hi hk hd
    (mass_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (C.priced_mass (p:=p) hc D hj hp hb he hl hf e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
