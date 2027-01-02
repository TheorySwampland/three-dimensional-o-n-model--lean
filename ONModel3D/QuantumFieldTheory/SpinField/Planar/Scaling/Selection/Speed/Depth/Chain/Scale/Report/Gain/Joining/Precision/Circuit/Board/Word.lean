module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Spread

/-! Use all actual fine words in the independent components, multiplying their signed kernel coefficients once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)
open Roster (Words pull)
open Raise (Touched)
open Function (update)
open Exterior (Separate)
variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
    {T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    (hT : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r U O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "D₀" => (And.right (mem_packets.mp hd))
local notation "Z₀" => vacant U B D
local notation "Y₀" => Cluster.site (And.right (mem_packets.mp hd))
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter (Word)
open Turn
open Draw (Marked Choice)
open Regroup (options Far)
open Parent (Central)

variable {J : Finset (Grid m)} {S : Finset (Finset Site)} {M : Finset Site}
    (pad : A) (P L : Site → Word A m → Law A) (a : Words A U)
    (V : Space F (r*(1/2+δ)) r B)
    (C : ∀ j, Space F (r*u) r {position (vacant U B D) j})
    (c : Choice m H S D) (w₀ : Far m (U \ M) c)
    (hM : M ⊆ B) (hP : ∀ y ∈ U, Central J (P y)) (hL : ∀ y ∈ U, Central J (L y))

local notation "d₂" => assembled g η J pad P L l.edge l.small l.lattice d W U S
local notation "s₀" => scattered g η J pad P L l.edge l.small l.lattice d W U
local notation "e" => ((Packet.enumerate (And.right (mem_packets.mp hd))))
set_option maxHeartbeats 1600000

def costAt (J : Finset (Grid m)) (x : Input A J c w₀) :=
  ∏ i, Regroup.active (Roster.pay pad P a (x i)) (Roster.pay pad L a (x i)) i.val
    (Regroup.discarded m (c i).val (w₀ i).val)

def bodies (J : Finset (Grid m)) (x : Input A J c w₀) :
    ∀ i, Space F (v₀) r (Y₀ i) :=
  fun i : Fin D.card =>
    body g l η d W J (Draw.mem_choices.mp (c (e i)).property).2.1
      (Draw.output_choice c (e i)) (w₀ (e i)) (x (e i))

theorem selected_at (J : Finset (Grid m)) :
    selectedAt g l η hB hd d W pad P L a V C c J w₀ =
      ∑ x : Input A J c w₀,
        costAt pad P L a c w₀ J x • focus g l η hB hd V (bodies g l η hd d W c w₀ J x) C := by
  let R (i : ↥D) := Words A (area J i.val (w₀ i).val)
  let k (i : Fin D.card) (b : R (e i)) :=
    body g l η d W J (Draw.mem_choices.mp (c (e i)).property).2.1
      (Draw.output_choice c (e i)) (w₀ (e i)) b
  let p (i : ↥D) (b : R i) :=
    Regroup.active (Roster.pay pad P a b) (Roster.pay pad L a b) i.val
      (Regroup.discarded m (c i).val (w₀ i).val)
  exact focus_left g l η hB hd V C (R := R) k p

include hM hP hL in
theorem active_at :
    focus g l η hB hd V
        (fun i => d₂ (Y₀ i) (touches hd a i)) C =
    ∑ c : Choice m H S D, Draw.cost c •
      ∑ w₀ : Far m (U \ M) c, ∑ x : Input A J c w₀,
        costAt pad P L a c w₀ J x • focus g l η hB hd V (bodies g l η hd d W c w₀ J x) C := by
  rw [spread]
  refine sum_congr rfl fun c _ => congrArg (Draw.cost c • ·) ?_
  rw [select g l η hB hd d W pad P L a V C c hM hP hL]
  exact sum_congr rfl fun w _ => selected_at g l η hB hd d W pad P L a V C c w J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
