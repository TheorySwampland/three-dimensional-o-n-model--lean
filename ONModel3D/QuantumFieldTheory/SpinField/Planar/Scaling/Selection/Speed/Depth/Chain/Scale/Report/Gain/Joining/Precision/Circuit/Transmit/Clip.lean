module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Trim

/-! The next board reads entries only on its actual connected labels, so trimming the step leaves the physical update unchanged. -/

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

set_option maxHeartbeats 1800000

omit [Fintype C] in
theorem trim_board (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (x : Words C U) :
    Board.board g l η hB hd old (Circuit.trim (labels H U) d) W x =
      Board.board g l η hB hd old d W x := by
  have he (i : Fin D.card) :
      Circuit.trim (labels H U) d (Cluster.site (mem_packets.mp hd).2 i) (Board.touches hd x i) =
        d (Cluster.site (mem_packets.mp hd).2 i) (Board.touches hd x i) := by
    have hh : Cluster.site (mem_packets.mp hd).2 i ∈ labels H U :=
      (mem_filter.mp ((mem_packets.mp hd).1 (((mem_packets.mp hd).2.enumerate i).property))).1
    rw [trim_at hh]
  unfold Board.board Raise.active
  rw [funext he]

variable {g l h b d d' W pad P K}

theorem Update.clipped (hu : Update g l h b d d' W pad P K U A Q Q' (o := o)) :
    Update g l h b d (Circuit.trim (labels H A) d') W pad P K U A Q Q' (o := o) := by
  refine ⟨hu.current,hu.next,hu.invariant,hu.core,hu.central,hu.old,hu.vacuum,?_⟩
  intro M T hM hT z a
  rw [trim_board,hu.expand]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
