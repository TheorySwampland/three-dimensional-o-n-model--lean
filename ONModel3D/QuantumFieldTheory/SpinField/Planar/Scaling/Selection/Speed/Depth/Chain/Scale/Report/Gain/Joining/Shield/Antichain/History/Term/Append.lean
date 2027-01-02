module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Term.Entry

/-! On one fixed arrival, append all the newly free coordinates to the existing joint test. Keep the support and letter norms at their original layer before the common dilation. -/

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

open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (coreSites pull)
open Precision.Circuit.Transmit (Scope target)
open Precision.Circuit.Board (available vacant)
open Precision.Raise (Touched)
open Translation.Packet (mem_packets)
open Turn
open Real (exp)
variable [Fintype B] {C : Course F B m a u r H δ} {p : Marked}
local notation "v₀" => r*(1/2+δ)
local notation "J" => zone m C.width
local notation "U₀" => Join.held A j V
local notation "M₀" => parents A j V
local notation "P₀" => target m (parents A j V) p
local notation "I₀" => Join.requested (zone m C.width) A (j+1) (target m (parents A j V) p)
local notation "R₀" => options m (C.area (j+1) \ parents A j V) p

open Acceleration.Register (size)
open Arrival (active amount amount_nonneg)
open Prune (expense expense_nonneg)

variable {z : ↥L.nodes → B} {k : ℕ} (b : ℝ) (g : ℕ → Marked → ℝ)
    (D : Term B F (r*(1/2+δ)) r L V) (s : Step C A N j V p)
    (e : ↥(options m (C.area (j+1) \ parents A j V) p)) (w : Words B V)
local notation "D₀" => active (And.right (mem_packets.mp s.compatible)) e
local notation "T₀" => Join.ordinary J I₀ V e.val
local notation "F₀" => Join.free (sites A j) V e.val
local notation "I₁" => Join.changed (sites A j) V e.val
variable (y : Touched B (active (And.right (mem_packets.mp s.compatible)) e))
    (c : Words B (Join.ordinary (zone m C.width)
      (Join.requested (zone m C.width) A (j+1) (target m (parents A j V) p)) V e.val))

namespace Step

def multiplier :=
  exp (b * ((I₁).card:ℝ) + g j p * (size p.1:ℝ)) * Prune.expense C.W c *
    Arrival.amount (C.d j) D₀ y

def extend : Term B F (v₀) r L P₀ where
  Label := D.Label × Words B F₀
  frozen i := captureWord (A:=A) (j:=j) (Z:=U₀) subset_union_right (D.frozen i.1) (pull subset_union_left
    (Prune.slice s.scope s.compatible e (I:=I₀) («J»:=J) C.pad (s.divide e) w y c i.2))
  graph i := Prune.mount s.scope s.compatible e (I:=I₀) inter_subset_left C.scheme C.length C.η
    (s.divide e) (D.graph i.1) (fun k => C.d j _ (y k)) (C.W ∘ c) (C.W ∘ i.2)
  cost := D.cost * multiplier b g s e y c
  nonneg := mul_nonneg D.nonneg (mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (expense_nonneg ..)) (Arrival.amount_nonneg (C.d j) D₀ y))

def coefficient (t : Words B V → ℝ) (x : Words B P₀) :=
  Prune.ticket s.scope s.compatible e C.pad (C.kernel j) C.base (C.cost j)
    (s.divide e) w y c x * t w

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
