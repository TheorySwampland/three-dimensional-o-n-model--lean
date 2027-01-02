module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Outer

/-! Factor the full sum through the retained physical measure for each fixed word of the exterior packet. -/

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
variable (η : Wide) (hY : Y ⊆ A) (hd : D ∈ packets H (available H A Y))
local notation "W₁" => Record C (And.right (mem_packets.mp hd)) (Board.vacant A Y D)

include pad in
theorem evaluate {L : Type} [Fintype L] (q : L → Words C Y → Space F (v₀) r Y)
    (f : L → Words C A → ℝ) (T : Space F (v₀) r A →L[ℝ] ℝ) :
    (∑ x, Board.part g l η hY (q x) d' W T (f x) hd) =
      ∑ e : W₁, T (column g l d' W η hY hd e
        (∑ x, ∑ a, f x (outer pad hY hd e a) • q x a)) := by
  have he (x : L) : Board.part g l η hY (q x) d' W T (f x) hd =
      ∑ e : W₁, ∑ a, T (column g l d' W η hY hd e (q x a)) * f x (outer pad hY hd e a) := by
    rw [Board.part,← (Arrival.divide hY hd pad).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => ?_
    rw [column_at g l d' W pad η hY hd e (q x)]
    rfl
  rw [sum_congr rfl (fun x _ => he x),sum_comm]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype C] in
theorem evaluated_eq (e : W₁)
    {T : Space F (v₀) r A →L[ℝ] ℝ} (hT : Reading η o Placement.empty T)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    {x y : Space F (v₀) r Y} (he : Board.EqualAt η o x y) :
    T (column g l d' W η hY hd e x) = T (column g l d' W η hY hd e y) :=
  column_eq g l d' W η hY hd e hi he Placement.empty T
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩ hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
