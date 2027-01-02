module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Transmit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Normalize

/-! Divide the switched board by the same pressure as the original reading, keeping the cost of each selected packet explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset Acceleration Turn Precision.Circuit
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry)
open Translation.Packet (packets mem_packets)
open Board (available)
open Regroup (options mem_options Far together)
open Draw (Marked Choice)
open Transmit (Scope target)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X : Finset Site}
    {T : Finset (Finset Site)} {p : Marked}


open Network Network.Flow Calibration Letter.Period.Magnetic
open Roster (Words)
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Report (zone)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Transmit (Update raw whole after)

variable (s : Scope m U A B Z M)
    {κ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)
    {C : Type} [Fintype C]
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
    (f : Words C Z → Words C A → ℝ)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}

local notation "J₀" => zone m t
local notation "L₀" => (fun _ : Site => K)
local notation "F₁" => Transmit.raw (η := η) s g l old d W f Q

set_option maxHeartbeats 1800000
variable (hu : Update g l h b d d' W pad P K U A Q Q' (o := o))

open Transmit (branch charged)

include hu in
theorem charge (w : Finset Site → ℝ) (α : ℝ) (hw : ∀ Y, 0 < w Y) (hX : X ⊆ Z) :
    required g l η s.initial old d W Q (fun x =>
      (Law.array (Roster.lawsAt pad P x)).mean (f (Roster.pull s.stops x))) X / α =
    ∑ p ∈ Draw.attached m H (labels H U) M, Turn.Draw.price p.1 *
      ((∏ Y ∈ p.1, w Y) * if p.1 ∈ packets H (available H U B) then
        if X ⊆ Register.support p.1 then
          Transmit.branch s g l old d d' W pad P K f η J₀ Q' w α p else 0 else 0) := by
  rw [transmit s g l h b old d d' W pad P K f hu hX,sum_div]
  refine sum_congr rfl fun p _ => ?_
  by_cases hx : X ⊆ Register.support p.1
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hp : p.1 ∈ packets H (available H U B)
    · rw [dite_eq_left hp,ite_eq_left hp,mul_div_assoc]
      exact congrArg (Turn.Draw.price p.1 * ·)
        (charged s hp g l old d d' W pad P K f w α η J₀ Q' hw)
    rw [dite_eq_right hp,ite_eq_right hp,mul_zero,mul_zero,mul_zero,zero_div]
  rw [ite_eq_right hx,ite_eq_right hx,ite_self,zero_div,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
