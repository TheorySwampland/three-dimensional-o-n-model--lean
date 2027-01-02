module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Untouched

/-! The whole signed price at a complete assignment is the retained price times the transmitted one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words Ledger pull retained far)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000
variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

local notation "M₀" => target m M p
local notation "R₀" => retained J Z p v
local notation "C₀" => vacant A (target m M p) T
local notation "D₀" => together p c v w
local notation "I₀" => Roster.line J Z p c v w
local notation "E₀" => labels H U
open Calibration.Parent (Central)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Letter.Period.Magnetic.Report (zone)
open Roster (coreSites)
open Regroup (discarded)

variable {C : Type} [Fintype C] (pad : C) (P L : Site → Word C m → Law C)
    (a : Words C A) (x : Words C U)
    (hP : ∀ y ∈ A, Central J (P y)) (hL : ∀ y ∈ A, Central J (L y))
variable {t : ℝ} (K : Word C m → Law C) (g : Geometry m H r u δ)
    (hj : Roster.Core H (zone m t))

local notation "J₀" => zone m t
local notation "X₀" => retained (zone m t) Z p v
local notation "S₀" => Roster.rest U (Roster.line (zone m t) Z p c v w)
local notation "L₀" => (fun _ : Site => K)

include s hp ht g hj in
theorem payment
    (hP : ∀ y ∈ A, Central (zone m t) (P y)) (hK : Central (zone m t) K) :
    let r := s.ledger g hj hp ht c v w
    let x₀ := Roster.pull (s.local_sites hp v J₀) x
    let x₁ := fun i : ↥T => Roster.pull (r.inside (some (.inl i))) x
    let x₂ := visible J₀ (Y := C₀) (fun j => r.inside (some (.inr j))) x
    Regroup.factors p c (Roster.pay pad P a x) (Roster.pay pad L₀ a x) v w =
      retain v pad P L₀ J₀ x₀ (Roster.pull (s.next hp) a) *
        Board.subtotal (B := M₀) pad P L₀ a c w K x₁ x₂ := by
  let h := s.ledger g hj hp ht c v w
  have hL : ∀ y ∈ A, Central J₀ (L₀ y) := fun _ _ => hK
  have he (i : ↥T) : far J₀ c w i ⊆ U := h.inside (some (.inl i))
  have hj' (j : ↥(C₀)) : Roster.ordinary J₀ (C₀) j ⊆ U := h.inside (some (.inr j))
  have hy : C₀ ⊆ A := sdiff_subset
  have hw : (∏ z ∈ C₀, Roster.pay pad L₀ a x z) =
      Board.charge (B := M₀) (D := T) pad a K t (visible J₀ hj' x) := by
    rw [← prod_attach]
    exact prod_congr rfl fun z _ => Transmit.pay J₀ z pad x hj' a K hK hy
  have hf : (∏ i, Regroup.active (Roster.pay pad P a x) (Roster.pay pad L₀ a x) i.val
        (discarded m (c i).val (w i).val)) =
      Board.costAt pad P L₀ a c w J₀ (fun i => Roster.pull (he i) x) :=
    prod_congr rfl fun i _ => actual_far ht c w pad P L₀ a x hP hL i (he i)
  dsimp only
  have hh := actual_near s hp v pad P L₀ a x hP hL
  refine (congrArg₂ (· * ·) hw (congrArg₂ (· * ·) hh hf)).trans ?_
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
