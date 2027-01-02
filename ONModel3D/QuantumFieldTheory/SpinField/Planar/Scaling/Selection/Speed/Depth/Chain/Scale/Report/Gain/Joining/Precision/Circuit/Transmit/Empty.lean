module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Terminal

/-! The empty marked choice has one retained subset, no paid factor, and the original corrected parent kernel. -/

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
    (hp : Draw.empty.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M Draw.empty)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) Draw.empty))

local notation "M₀" => target m M Draw.empty
local notation "R₀" => retained J Z Draw.empty v
local notation "C₀" => vacant A (target m M Draw.empty) T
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
local notation "X₀" => retained (zone m t) Z Draw.empty v

set_option maxHeartbeats 1800000
variable (w : Finset Site → ℝ) (α : ℝ)
open Translation.Packet (empty_packet)

def lone (m : ℕ) (A : Finset Site) : ↥(options m A Draw.empty) :=
  ⟨∅,mem_options.mpr (kept m A Draw.empty.2)⟩

theorem only (v : ↥(options m A Draw.empty)) : v.val = ∅ :=
  subset_empty.mp (mem_options.mp v.property).1

@[instance_reducible] def unique (m : ℕ) (A : Finset Site) : Unique ↥(options m A Draw.empty) :=
  ⟨⟨lone m A⟩,fun v => Subtype.ext (only v)⟩

theorem target_empty (m : ℕ) (M : Finset Site) :
    target m M Draw.empty = M := by
  simp [target,Draw.output,Draw.empty]

theorem retained_empty (J : Finset (Grid m)) (Z : Finset Site) :
    retained J Z Draw.empty v = Z ∪ Roster.coreSites J M := by
  unfold retained Roster.claim
  rw [only,← target,target_empty]
  simp [Register.support]

theorem retain_empty (J : Finset (Grid m))
    (x : Words C (retained J Z Draw.empty v)) (a : Words C M₀) :
    retain v pad P L₀ J x a = ∏ y ∈ M, Roster.pay pad P a x y := by
  have he : discarded m Draw.empty v.val = ∅ := by
    simp [discarded,Register.output,Draw.empty]
  rw [retain,Regroup.active,he]
  exact prod_congr (target_empty m M) fun y _ => ite_eq_right (notMem_empty y)

theorem resize_empty (η : Wide) (J : Finset (Grid m))
    (x : Words C (retained J Z Draw.empty v)) (a : Words C M₀) :
    resize s hp v g l old d W pad P K η J x w a =
      (∏ y ∈ M, Roster.pay pad P a x y) • state s hp v g l old d W η J x := by
  rw [resize,show Draw.empty.1 = ∅ from rfl,prod_empty,inv_one,one_smul,hold,retain_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
