module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Division

/-! Recover a child word from its old, active, ordinary and free letters without changing any chosen position. -/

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
variable (η : Wide) (w : Finset Site → ℝ)
local notation "D₁" => Arrival.active (And.right (mem_packets.mp hp)) v
local notation "U₀" => Board.vacant (place J Z I p v) B (Subtype.val v)
variable {T R : Finset Site}
    (h : Division (Board.vacant (place J Z I p v) B v.val) T R)
    (z : Words C B) (y : Touched C (Arrival.active (mem_packets.mp hp).2 v))
    (c : Words C T) (e : Words C R)

def slice : Words C X₀ :=
  fill s hp v pad J z (h.place c e) y

local notation "X₁" => slice s hp v pad h z y c e

omit [Fintype C] in
theorem slice_old : Roster.pull (old s v J I) X₁ = z :=
  (fill_data s hp v pad z (h.place c e) y).1

omit [Fintype C] in
theorem slice_touched : touches (packet hp v J I Z) X₁ = y :=
  (fill_data s hp v pad z (h.place c e) y).2.1

omit [Fintype C] in
theorem slice_vacant : rests B v.val X₁ = h.place c e :=
  (fill_data s hp v pad z (h.place c e) y).2.2

omit [Fintype C] in
theorem slice_at (i : ↥(U₀)) :
    X₁ ⟨i.val,(mem_sdiff.mp i.property).1⟩ =
      h.place c e ((U₀).equivFin i) := by
  rw [← slice_vacant s hp v pad h z y c e]
  unfold rests
  exact congrArg X₁ (Subtype.ext
    (congrArg (fun j : ↥(U₀) => j.val) ((U₀).equivFin.symm_apply_apply i)).symm)

omit [Fintype C] in
theorem slice_fixed (i : ↥T) :
    X₁ ⟨i.val,(mem_sdiff.mp (h.left i.property)).1⟩ = c i :=
  (slice_at s hp v pad h z y c e ⟨i.val,h.left i.property⟩).trans (h.at_left c e i)

omit [Fintype C] in
theorem slice_free (i : ↥R) :
    X₁ ⟨i.val,(mem_sdiff.mp (h.right i.property)).1⟩ = e i :=
  (slice_at s hp v pad h z y c e ⟨i.val,h.right i.property⟩).trans (h.at_right c e i)

include s hp pad h in
theorem slice_sum (f : Words C X₀ → ℝ) :
    (∑ x, f x) = ∑ z, ∑ y, ∑ c, ∑ e, f (slice s hp v pad h z y c e) := by
  rw [Arrival.word_sum (old s v J I) (packet hp v J I Z) pad f]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h.sum _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
