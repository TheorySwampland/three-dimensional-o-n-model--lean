module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Fold

/-! For every exterior packet, the genuine active product gives the corresponding component of the next partition with its retained word. -/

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

set_option maxHeartbeats 3600000
variable (hu : Update g l h b d d' W pad P K U A Q Q' (o := o))

local notation "V₀" => (state s hp v g l old d W η (zone m t))
variable (ha : p ∈ Draw.attached m H (labels H U) M)

include hu ha in
theorem term :
    (∑ c : Choice m H E₀ T,
      Draw.cost c • Roster.readRow pad P L₀ (raw (η := η) s g l old d W f Q) p c M) =
    ∑ v : ↥(options m (A \ M) p), ∑ x : Words C (retained J₀ Z p v),
      Board.part g l η (s.next hp) (hold s hp v g l old d W pad P K η J₀ x)
        d' W Q' (f (Roster.pull subset_union_left x)) ht := by
  simp only [Roster.readRow,Regroup.activatedSum,Board.part,smul_eq_mul]
  refine (order (I := Choice m H E₀ T) (J := Words C U) (K := Words C A)
    (V := ↥(options m (A \ M) p)) (W := fun c => Far m (A \ M) c)
    (X := fun v => Words C (retained J₀ Z p v)) (fun c => Draw.cost c)
    (fun c x a v w => Regroup.factors p c (Roster.pay pad P a x)
      (Roster.pay pad L₀ a x) v w * raw (η := η) s g l old d W f Q (together p c v w) x a)
    (fun c a v w x => ∑ x₁ : Board.Input C J₀ c w, ∑ x₂ : Board.Private C m t (C₀),
      probe s hp ht c v w g l h b old d W Q' x x₁ x₂ *
        reward s hp c v w pad P K f a x x₁ x₂)
    (fun c a v w => integral s hp ht c v w g l h b old d W pad hu.core ha hu.current
      hu.next hu.invariant P K hu.central hu.old hu.vacuum f a)).trans ?_
  exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
    (fold s hp ht v g l h b old d d' W pad P K f hu x a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
