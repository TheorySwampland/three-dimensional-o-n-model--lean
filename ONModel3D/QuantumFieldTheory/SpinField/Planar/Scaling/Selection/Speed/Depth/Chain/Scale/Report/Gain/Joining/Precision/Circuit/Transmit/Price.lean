module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Code

/-! Factor the same positive fee from every selected support and identify the resulting child read in the register convention. -/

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
    (v : ↥(options m (A \ M) p))

local notation "M₀" => target m M p
local notation "R₀" => retained J Z p v
local notation "C₀" => vacant A (target m M p) T
local notation "E₀" => labels H U
open Network Network.Flow Calibration
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Report (zone)
open Exterior (Reading Separation)
open Board (focus)
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)
variable {C : Type} [Fintype C]
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
    (f : Words C Z → Words C A → ℝ)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}

local notation "J₀" => zone m t
local notation "L₀" => (fun _ : Site => K)
local notation "X₀" => retained (zone m t) Z p v

set_option maxHeartbeats 1800000
variable (w : Finset Site → ℝ) (α : ℝ)
variable (hu : Update g l h b d d' W pad P K U A Q Q' (o := o)) (hw : ∀ X, 0 < w X)

include hu hw in
theorem scaled :
    Board.read g l η s.initial old d W Q (fun x =>
      (Law.array (Roster.lawsAt pad P x)).mean (f (Roster.pull s.stops x))) / α =
    ∑ p ∈ Draw.attached m H (labels H U) M, Draw.price p.1 *
      ((∏ X ∈ p.1, w X) * if p.1 ∈ packets H (available H U B) then
        branch s g l old d d' W pad P K f η J₀ Q' w α p else 0) := by
  rw [split s g l h b old d d' W pad P K f hu,sum_div]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ packets H (available H U B)
  · rw [dite_eq_left hp,ite_eq_left hp,mul_div_assoc]
    exact congrArg (Draw.price p.1 * ·)
      (charged s hp g l old d d' W pad P K f w α η J₀ Q' hw)
  rw [dite_eq_right hp,ite_eq_right hp,mul_zero,mul_zero,mul_zero,zero_div]

include hu hw in
theorem coded :
    Board.read g l η s.initial old d W Q (fun x =>
      (Law.array (Roster.lawsAt pad P x)).mean (f (Roster.pull s.stops x))) / α =
    ∑ V ∈ Draw.accepted m H (labels H U) M, (∏ i ∈ V, Draw.unit w i) *
      Draw.pull (Draw.eligible m H (labels H U) (available H U B) M)
        (branch s g l old d d' W pad P K f η J₀ Q' w α) V :=
  (scaled s g l h b old d d' W pad P K f w α hu hw).trans (Draw.coded _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
