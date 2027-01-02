module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Whole

/-! A mixed switch difference filters only the first near packet in the exact transition to the parent reading. -/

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

include hu in
theorem transmit (hX : X ⊆ Z) :
    required g l η s.initial old d W Q
      (fun x => (Law.array (Roster.lawsAt pad P x)).mean (f (Roster.pull s.stops x))) X =
    ∑ p ∈ Draw.attached m H (labels H U) M,
      if X ⊆ Register.support p.1 then Turn.Draw.price p.1 *
        if hp : p.1 ∈ packets H (available H U B) then
          after s hp g l old d d' W pad P K f η J₀ Q' else 0 else 0 := by
  refine Eq.trans ?_ ((Roster.batch pad P L₀ (selected (F₁) X) g.geometry
    s.full s.projects s.reserved).trans ?_)
  · rw [← sum_attach]
    unfold required
    refine sum_congr rfl fun D _ => ?_
    by_cases hx : X ⊆ Register.support D.val
    · rw [ite_eq_left hx,Board.part]
      refine sum_congr rfl fun x _ => ?_
      change Q (Board.board g l η s.initial D.property old d W x) *
        (Law.array (Roster.lawsAt pad P x)).mean (f (Roster.pull s.stops x)) = _
      rw [Law.mean,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [selected,ite_eq_left hx,Transmit.raw,dite_eq_left D.property,smul_eq_mul]
      ring
    simp only [selected,ite_eq_right hx,smul_zero,sum_const_zero]
  refine sum_congr rfl fun p ha => ?_
  change (if p.1 ∈ packets H (available H U B) then Turn.Draw.price p.1 •
    (∑ T ∈ packets H (available H A (target m M p)),
      ∑ c : Choice m H (labels H U) T,
        Draw.cost c • Roster.readRow pad P L₀ (selected (F₁) X) p c M)
    else 0) = _
  by_cases hp : p.1 ∈ packets H (available H U B)
  · rw [ite_eq_left hp,dite_eq_left hp,smul_eq_mul,
      selected_sum s hp pad P L₀ (F₁) g.geometry hX,
      whole s hp g l h b old d d' W pad P K f hu ha,mul_ite,mul_zero]
  rw [ite_eq_right hp,dite_eq_right hp,mul_zero,ite_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
