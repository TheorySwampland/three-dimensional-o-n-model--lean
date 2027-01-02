module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Restrict

/-! The genuine board carries the point vacuum exactly through an empty child window and its physical change of scale. -/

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
open Board (start)
open Support (unit point)
variable (η : Wide)

omit [Fintype C] in
theorem idle_blank (h : Y = ∅) (x : Fin Y.card → C) :
    Raise.idle g η l.small l.lattice W Y x =
      point η (unit F (r*u) r Y) := by
  subst Y
  let L := Raise.ordinary g l.small l.lattice ∅
  have he : (fun i => Support.toSingle r (W (x i))) =
      (fun _ => point η (unit F u r {0})) :=
    funext fun j => Fin.elim0 j
  rw [Raise.idle,he,L.product_point]
  exact congrArg (point η) (Seed.assemble_unit L)

omit [Fintype C] in
theorem board_blank (h : X = ∅) (hD : D = ∅) (hd : D ∈ packets H (available H X ∅))
    (x : Words C X) :
    Board.board g l η (empty_subset X) hd (Board.start C F (v₀) r η) d W x =
      point η (unit F (v₀) r X) := by
  subst D
  have he : vacant X ∅ ∅ = ∅ := by simp [Board.vacant,h]
  rw [Board.board,Board.active_empty,idle_blank g l W η he]
  unfold Board.start
  rw [Board.RoomFor.glue_units,Board.RoomFor.glue_units]

theorem read_blank (hX : X = ∅) (hY : X ⊆ A)
    (e : Words C X → Space F (v₀) r X)
    (he : ∀ x, e x = point η (unit F (v₀) r X))
    (T : Space F (v₀) r A →L[ℝ] ℝ) (y : Words C A → ℝ) :
    Board.read g l η hY e d W T y =
      Board.read g l η (empty_subset A) (Board.start C F (v₀) r η) d W T y := by
  subst X
  rw [funext he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
