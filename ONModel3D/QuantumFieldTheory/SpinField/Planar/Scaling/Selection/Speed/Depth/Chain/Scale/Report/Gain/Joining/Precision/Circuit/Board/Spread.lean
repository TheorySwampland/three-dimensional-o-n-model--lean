module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Component

/-! Independently choose the marked preimage of each observed output, with its full registration price. -/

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

def selected (J : Finset (Grid m)) (c : Choice m H S D) :=
  focus g l η hB hd V
    (fun i => scattered g η J pad P L l.edge l.small l.lattice d W U
      (Y₀ i) (c (e i)).val (touches hd a i)) C

theorem spread :
    focus g l η hB hd V
        (fun i => d₂ (Y₀ i) (touches hd a i)) C =
    ∑ c : Choice m H S D, Draw.cost c • selected g l η hB hd d W pad P L a V C J c := by
  let k (i) (b : ↥(Draw.choices m H S (e i).val)) :=
    s₀ (Y₀ i) b.val (touches hd a i)
  have hh (i : Fin D.card) :
      d₂ (Y₀ i) (touches hd a i) =
        ∑ b : ↥(Draw.choices m H S (e i).val), Draw.price b.val.1 • k i b :=
    (sum_attach _ (fun b => Draw.price b.1 • s₀ (Y₀ i) b (touches hd a i))).symm
  rw [funext hh]
  exact focus_left g l η hB hd V C (R := fun X => ↥(Draw.choices m H S X.val))
    k (fun _ b => Draw.price b.val.1)

include hd in
theorem unprotected (hM : M ⊆ B) (i : ↥D) : i.val ⊆ U \ M := by
  intro x hx
  have hr := Register.subset_support i.property hx
  exact mem_sdiff.mpr ⟨active_inside hd hr,
    fun hm => (active_away hd) _ (hM hm) _ hr ((Register.lattice H).self x)⟩

abbrev Input (A : Type) (J : Finset (Grid m)) (c : Choice m H S D)
    (w₀ : Far m (U \ M) c) :=
  ∀ i, Roster.Words A (area J i.val (w₀ i).val)

def selectedAt (J : Finset (Grid m)) (w₀ : Far m (U \ M) c) :=
  focus g l η hB hd V
    (fun i => ∑ x, shade g l η pad P L d W a J (Draw.mem_choices.mp (c (e i)).property).2.1
      (Draw.output_choice c (e i)) (w₀ (e i)) x) C

include hM hP hL in
theorem select :
    selected g l η hB hd d W pad P L a V C J c =
      ∑ w₀ : Far m (U \ M) c, selectedAt g l η hB hd d W pad P L a V C c J w₀ := by
  let R (i : ↥D) := ↥(options m (U \ M) (c i).val)
  let k (i : Fin D.card) (b : R (e i)) :=
    ∑ x, shade g l η pad P L d W a J (Draw.mem_choices.mp (c (e i)).property).2.1
      (Draw.output_choice c (e i)) b x
  refine Eq.trans ?_ (focus_plain g l η hB hd V C (R := R) k)
  unfold selected
  refine congrArg (fun z => focus g l η hB hd V z C) (funext fun i => ?_)
  exact scattered_eq (p := (c (e i)).val) (Y := (e i).val) (M := M)
    g l η pad P L d W a (Draw.mem_choices.mp (c (e i)).property).2.1
    (Draw.output_choice c (e i)) (unprotected hd hM (e i)) hP hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
