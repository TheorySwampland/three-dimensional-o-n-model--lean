module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Remainder
import Mathlib.Tactic.Ring

/-! The last nonempty packet introduces a tail error with the same pressure as the original experiment. Its prefactor only depends on the fixed observed set and the terminal box. -/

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

open Calibration
open Precision.Circuit.Transmit (Update)

variable {γ B₀ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hQ : ∀ X, Reading C.η o Letter.Period.Magnetic.Placement.empty (C.Q X))
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision (Activity)
open Precision.Raise (shrinkCost)
open Precision.Circuit.Roster (coreSites)
open Shield.Terminal
local notation "J" => zone m C.width
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)
variable {R k : ℕ} (hm : 0 < m) (hb : 2 ≤ (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)) (hη : C.η.val ≤ 1/10)
    (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1)
variable {S : Finset Site} (e : ∀ z ∈ S, (j,z) ∈ L.nodes)
    (ht : C.Covered (single e) N) (f : Words B S → ℝ)

open Precision.Circuit.Board (terminalRate terminalRate_nonneg)
variable {K q t : ℝ}

def prefactor (K : ℝ) (k R : ℕ) (U : Finset Site) :=
  ‖C.Q U‖ * ((W^(2+k))^R * C.initialMass k) * terminalRate F B C.η r K H U

include hj hm hb hη hl hu hQ in
theorem quiet_error (hr : S ⊆ box R) (hf : ∀ x, |f x| ≤ 1)
    (hq : 1 ≤ q) (hd : Precision.Fast.On q (C.pieces N) (C.d N) t)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hK : Activity.size C.W ≤ K) :
    |C.quietValue (single_node e) (testAt e f) ht z j - C.observed j f / C.pressure| ≤
      C.prefactor K S.card R (C.area N) * ((W^3)^N * t) / |C.pressure| := by
  obtain ⟨Y,D',h₁,h₂,h₃⟩ := C.quiet_top hj z h b hQ hu hm hb hη hl e ht f hr
  rw [h₁,← h₂]
  refine (C.terminal_error (single_node e) (testAt e f) D'
    (fun x hx => (single_height e x hx).trans_lt hj) (testAt_bound e hf)
    hq hd ht₀ ht₁ hK).trans ?_
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
    (mul_nonneg (terminalRate_nonneg ..) ht₀)).trans_eq ?_
  unfold growth prefactor
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
