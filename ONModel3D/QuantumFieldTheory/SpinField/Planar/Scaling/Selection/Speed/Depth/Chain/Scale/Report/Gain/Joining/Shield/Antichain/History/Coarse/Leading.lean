module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Stable

/-! Use the same physical reader on the retained sites to estimate the leading term. Only finitely many readings are needed once the cover has become small. -/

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

open Calibration
open Precision.Circuit.Transmit (Update)
open Letter.Period.Magnetic.Report (vacuum)
variable {γ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hQ : ∀ X, Reading C.η o Letter.Period.Magnetic.Placement.empty (C.Q X))
    (hv : ∑ y, C.W y = vacuum F u C.η)
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
variable {k : ℕ} {Z₀ : ℝ}

def windowNorm (k : ℕ) :=
  ∑ X ∈ (box k ∪ box ⌈52*H⌉₊).powerset, ‖C.Q X‖

theorem window_nonneg (k : ℕ) : 0 ≤ C.windowNorm k :=
  sum_nonneg fun _ _ => norm_nonneg _

include hQ hv in
theorem leading_bound (hg : ∀ x, |g x| ≤ 1) (hV : V ⊆ box k ∪ box ⌈52*H⌉₊) :
    |C.leading ha g D| ≤ C.windowNorm k * mass D := by
  have hq : ‖C.Q V‖ ≤ C.windowNorm k :=
    single_le_sum (f:=fun X => ‖C.Q X‖) (fun _ _ => norm_nonneg _) (mem_powerset.mpr hV)
  unfold leading
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let z₀ : Words B V → ℝ := fun _ => g (stops A ha (D.frozen i))
  rw [Board.empty_part C.scheme C.length C.η D.inside _ _ _ _ _ (C.Q V) z₀
    (hQ _) (hQ _) hv (fun _ => rfl)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Activity.size,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (show |z₀ y| ≤ 1 from hg _)).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((C.Q V).le_opNorm _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

def StableBound (k : ℕ) (Z₀ : ℝ) :=
  ∃ U, V ⊆ U ∧ Linked H {0} U ∧
    weighted m U (mass D) ≤ W^(26*(j-1)) * Z₀ ∧
    (weighted m U (mass D) ≤ Z₀ ∨ |C.leading ha g D| ≤ C.windowNorm k * Z₀)

include hQ hv in
theorem local_leading (hg : ∀ x, |g x| ≤ 1)
    (hV : V ⊆ box k ∪ box ⌈52*H⌉₊) (hb : 1 ≤ W)
    (hm : weighted m U (mass D) ≤ Z₀) :
    |C.leading ha g D| ≤ C.windowNorm k * Z₀ :=
  (C.leading_bound ha g D hQ hv hg hV).trans
    (mul_le_mul_of_nonneg_left ((Coarse.below_weight hb (mass_nonneg _)).trans hm)
      (C.window_nonneg k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
