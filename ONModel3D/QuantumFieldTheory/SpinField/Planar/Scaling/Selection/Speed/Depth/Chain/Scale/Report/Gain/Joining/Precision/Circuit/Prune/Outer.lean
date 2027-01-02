module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Equate

/-! Separate an arbitrary outer board assignment from the previously retained parent word. -/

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

def seat {u' v' w' : ℝ} (h : Board.RoomFor r u' v' w' X Y Z)
    (a : Space F v' r Y) : Space F u' r X →L[ℝ] Space F w' r Z :=
  (h.fuse η).comp (N.product.flip a)

theorem seat_at {u' v' w' : ℝ} (h : Board.RoomFor r u' v' w' X Y Z)
    (a : Space F v' r Y) (x : Space F u' r X) : seat η h a x = h.glue η x a := rfl

def column (e : W₁) : Space F (v₀) r Y →L[ℝ] Space F (v₀) r A :=
  (seat η (Board.ready g l hY hd) (Raise.idle g η l.small l.lattice W (Board.vacant A Y D) e.2)).comp
    (seat η (Board.active_room g (Board.active_away hd)) (Raise.active g η (mem_packets.mp hd).2 d' e.1))

omit [Fintype C] in
theorem column_eq (e : W₁) (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    {x y : Space F (v₀) r Y} (he : Board.EqualAt η o x y) :
    Board.EqualAt η o (column g l d' W η hY hd e x) (column g l d' W η hY hd e y) :=
  (Board.ready g l hY hd).left_eq g.protect hi
    ((Board.active_room g (Board.active_away hd)).left_eq g.protect hi he _) _

def outer (e : W₁) (a : Words C Y) :=
  (Arrival.divide hY hd pad).symm (a,e)

omit [Fintype C] in
theorem column_at (e : W₁) (q : Words C Y → Space F (v₀) r Y) (a : Words C Y) :
    column g l d' W η hY hd e (q a) =
      Board.board g l η hY hd q d' W (outer pad hY hd e a) := by
  have hx := Arrival.divide_symm hY hd pad a e.1 e.2
  dsimp only at hx
  rw [Board.board,outer,hx.1,hx.2.1,hx.2.2]
  rfl

omit [Fintype C] in
theorem same_outer (e : W₁) {a b : Words C Y}
    (he : ∀ i : ↥Y, i.val ∈ Y ∩ V → a i = b i) :
    ∀ i : ↥A, i.val ∈ V → outer pad hY hd e a i = outer pad hY hd e b i := by
  intro i hi
  change (if h : i.val ∈ Y then a ⟨i.val,h⟩ else Raise.lookup _ pad e i.val) =
    (if h : i.val ∈ Y then b ⟨i.val,h⟩ else Raise.lookup _ pad e i.val)
  by_cases hy : i.val ∈ Y
  · rw [dite_eq_left hy,dite_eq_left hy]
    exact he ⟨i.val,hy⟩ (mem_inter.mpr ⟨hy,hi⟩)
  rw [dite_eq_right hy,dite_eq_right hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
