module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Lift

/-! Keep the complete old physical support even when some of its outgoing letters are never read. The selected graph is scaled from its original child sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)

include s hp hI g in
theorem fits (J : Finset (Grid m)) :
    Rebase.Inside m r δ (place J Z I p v) M₀ :=
  fun x hx => Transmit.fits s hp v g J x (sub v hI J Z hx)

def state (η : Wide) (J : Finset (Grid m)) (x : Words C (place J Z I p v)) :=
  Rebase.rise g η (fits s hp v hI g J)
    (Board.board g l η (old s v J I) (packet hp v J I Z) prior d W x)

def resize (η : Wide) (J : Finset (Grid m)) (x : Words C (place J Z I p v))
    (w : Finset Site → ℝ) (a : Words C M₀) :=
  scalar v pad P K w J x a • state s hp v hI g l prior d W η J x

theorem resize_off (η : Wide) (x : Words C X₀)
    (w : Finset Site → ℝ) (a : Words C M₀) (ha : ¬ (D₀ ⊆ I ∧ padded I pad a)) :
    resize s hp v hI g l prior d W pad P K η J x w a = 0 := by
  rw [resize,scalar,ite_eq_right ha,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
