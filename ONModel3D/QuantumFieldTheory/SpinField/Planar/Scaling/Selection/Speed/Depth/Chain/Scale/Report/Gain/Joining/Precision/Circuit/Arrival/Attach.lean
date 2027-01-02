module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Normalize

/-! Relate the charged scalar and activity word to the exact resized state, retaining all other coordinates as fixed parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained)
open Raise (Touched Record)
open Network Network.Flow
open Parent (Entries)
open Support (Space)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target retain Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} [Fintype C] {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X : Finset Site} {p : Marked}
    (v : ↥(options m (A \ M) p)) (pad : C)
    (P : Site → Word C m → Law C) (K : Word C m → Law C)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "L₀" => (fun _ : Site => K)
local notation "D₀" => discarded m p v.val
local notation "E₀" => Raise.marked (target m M p) (discarded m p v.val)
set_option maxHeartbeats 1100000
open Real (exp)
variable {κ : Type} {F : Frame κ} {r u δ : ℝ} {k t : ℝ}
    (d : Entries C F (r*(1/2+δ)) r) (w : Finset Site → ℝ)

local notation "s₀" => Register.size (Sigma.fst p)
open Slot (Mass)
open Parent (Length)
variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    {n : ℕ} (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide)
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (W : C → Mass F u)
local notation "D₁" => (active (And.right (mem_packets.mp hp)) v)
local notation "X₀" => vacant (retained J Z p v) B (Subtype.val v)

def fill (J : Finset (Grid m)) (z : Words C B)
    (a : Fin (vacant (retained J Z p v) B v.val).card → C)
    (y : Touched C D₁) : Words C (retained J Z p v) :=
  (divide (s.already J p v) (Scope.old_packet hp v J) pad).symm (z,y,a)

omit [Fintype C] in
theorem fill_data (z : Words C B) (a : Fin (X₀).card → C) (y : Touched C D₁) :
    let x := fill v pad s hp J z a y
    Roster.pull (s.already J p v) x = z ∧
    touches (Scope.old_packet hp v J) x = y ∧ rests B v.val x = a :=
  divide_symm (s.already J p v) (Scope.old_packet hp v J) pad z y a

theorem resize (x : Words C R₀) (a : Words C M₀) :
    Transmit.resize s hp v g l old d W pad P K η J x w a =
      scalar v pad P K w J x a • Transmit.state s hp v g l old d W η J x := by
  rw [Transmit.resize,Transmit.hold,scalar,mul_smul]

theorem fill_scalar (z : Words C B) (a : Fin (X₀).card → C)
    (y : Touched C D₁) (b : Words C M₀) :
    let x := fill v pad s hp J z a y
    let hv := Scope.old_packet hp v J
    Transmit.resize s hp v g l old d W pad P K η J x w b =
      scalar v pad P K w J x b •
        Rebase.rise g η (Transmit.fits s hp v g J)
          ((Board.ready g l (s.already J p v) hv).glue η
            ((Board.active_room g (Board.active_away hv)).glue η
              (old z) (Raise.active g η D₁ d y))
            (Raise.idle g η l.small l.lattice W X₀ a)) := by
  obtain ⟨h₁,h₂,h₃⟩ := fill_data v pad s hp z a y
  dsimp only
  rw [resize,Transmit.state,Board.board,h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
