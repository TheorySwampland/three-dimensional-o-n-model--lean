module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Equate

/-! Once unused ordinary letters are summed, the rescaled graph has exactly the original physical nodes on the smaller set of required inputs. -/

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
variable (η : Wide)
    (w : Finset Site → ℝ)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : ∑ a, W a = Report.vacuum F u η)

local notation "E₀" => Transmit.state s hp v g l prior d W η J
local notation "F₀" => state s hp v hI g l prior d W η J
local notation "Y₁" => Roster.rest (retained J Z p v) (fun _ : Unit => place J Z I p v)
local notation "Z₁" => Finset.image Action.Port.letter Y₁

omit [Fintype C] in
include hi in
theorem cropped {O : Family} {T : Space F (v₀) r M₀ →L[ℝ] ℝ}
    (hO : Separation F (v₀) r M₀ O) (hT : Reading η o O T)
    (x : Words C R₀) :
    T (Rebase.rise g η (Transmit.fits s hp v g J)
      (Action.sheet g l η (s.already J p v) (Scope.old_packet hp v J)
        (Action.silenced η Z₁ (Action.data (s.already J p v) prior d W x pad)))) =
      T (F₀ (Roster.pull (sub v hI J Z) x)) := by
  have h₁ := Action.render_sheet g l η (s.already J p v) (Scope.old_packet hp v J)
  have h₂ := (h₁.mute Z₁).rise (Transmit.fits s hp v g J)
  rw [Transmit.bundle_less (sub v hI J Z)] at h₂
  have h₃ := (Action.render_sheet g l η (old s v J I) (packet hp v J I Z)).rise (fits s hp v hI g J)
  rw [state,← Action.restricted g l η (old s v J I) (packet hp v J I Z)
    prior d W x pad (sub v hI J Z)]
  exact h₂.same h₃ hT hO hi _

include hi hw pad in
theorem hidden (z : Words C X₀ → ℝ) :
    Board.EqualAt η o
      (∑ x : Words C R₀, z (Roster.pull (sub v hI J Z) x) • E₀ x)
      (∑ y : Words C X₀, z y • F₀ y) := by
  intro O T hO hT
  let h := sub v hI J Z
  let q (y : Unit → Words C X₀) := T (F₀ (y ()))
  have he := Action.integrate g l η W (s.already J p v) (Scope.old_packet hp v J)
    prior d pad (Transmit.see h)
    (Rebase.tested g η (Transmit.fits s hp v g J) hT.tested)
    (Transmit.rest_vacant (old s v J I) (packet hp v J I Z)) hw
    (fun y => z (y ())) q
    (fun x => cropped s hp v hI g l prior d W pad η hi hO hT x)
  simp only [map_sum,map_smul,smul_eq_mul]
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
