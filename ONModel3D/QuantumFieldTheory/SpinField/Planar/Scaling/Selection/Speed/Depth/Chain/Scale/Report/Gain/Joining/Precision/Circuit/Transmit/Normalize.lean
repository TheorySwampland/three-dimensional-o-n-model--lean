module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Retain

/-! Charge each original selected support once, before the next actual board evaluation. -/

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

def resize (η : Wide) (J : Finset (Grid m)) (x : Words C (retained J Z p v))
    (w : Finset Site → ℝ) (a : Words C M₀) :=
  (∏ X ∈ p.1, w X)⁻¹ • hold s hp v g l old d W pad P K η J x a

def branch (η : Wide) (J : Finset (Grid m)) (Q' : Space F (v₀) r A →L[ℝ] ℝ)
    (w : Finset Site → ℝ) (α : ℝ) (p : Marked) :=
  if hp : p.1 ∈ packets H (available H U B) then
    ∑ v : ↥(options m (A \ M) p), ∑ x : Words C (retained J Z p v),
      Board.read g l η (s.next hp) (resize s hp v g l old d W pad P K η J x w)
        d' W Q' (f (Roster.pull subset_union_left x)) / α
  else 0

theorem linear (η : Wide) (hB : B ⊆ U) (Q : Space F (v₀) r U →L[ℝ] ℝ)
    (y : Words C U → ℝ) (z : ℝ) :
    Board.read g l η hB (fun x => z • old x) d W Q y =
      z * Board.read g l η hB old d W Q y := by
  simp only [Board.read,Board.part,mul_sum]
  refine sum_congr rfl fun D _ => sum_congr rfl fun x _ => ?_
  simp only [Board.board,Board.RoomFor.glue,map_smul,_root_.smul_apply,smul_eq_mul,mul_assoc]

include hp in
theorem charged (η : Wide) (J : Finset (Grid m)) (Q' : Space F (v₀) r A →L[ℝ] ℝ)
    (hw : ∀ X, 0 < w X) :
    after s hp g l old d d' W pad P K f η J Q' / α =
      (∏ X ∈ p.1, w X) * branch s g l old d d' W pad P K f η J Q' w α p := by
  have hz := (prod_pos (fun X (_ : X ∈ p.1) => hw X)).ne'
  rw [branch,dite_eq_left hp,after]
  simp only [sum_div,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
  unfold resize
  rw [linear,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hz,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
