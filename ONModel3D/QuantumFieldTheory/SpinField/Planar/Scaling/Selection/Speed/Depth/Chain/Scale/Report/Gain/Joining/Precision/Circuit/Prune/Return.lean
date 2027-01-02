module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Return

/-! On an empty marked history a test of stopped letters alone sees exactly the previous signed graph, without a row fee. -/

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
    (s : Scope m U A B Z M) (hp : Draw.empty.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) Draw.empty)) (hI : I ⊆ target m M Draw.empty)

local notation "R₀" => retained J Z Draw.empty v
local notation "M₀" => target m M Draw.empty
local notation "D₀" => discarded m Draw.empty v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I Draw.empty v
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
local notation "Y₁" => Roster.rest (retained J Z Draw.empty v) (fun _ : Unit => place J Z I Draw.empty v)
local notation "Z₁" => Finset.image Action.Port.letter Y₁
variable (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)
local notation "R₁" => Transmit.resize s hp v g l prior d W pad P K η J
local notation "S₁" => resize s hp v hI g l prior d W pad P K η J
open Translation.Packet (empty_packet)
variable (Q₀ : Space F (r*(1/2+δ)) r (target m M Draw.empty) →L[ℝ] ℝ)
    {Q₁ : Space F (r*(1/2+δ)) r Z →L[ℝ] ℝ}
    (h₁ : Reading η o Placement.empty Q₁) (h₀ : Reading η o Placement.empty Q₀)

include hi hw hP hK h₀ in
theorem unused (z : Words C Z → ℝ) :
    (∑ x : Words C X₀, ∑ a, Q₀ (S₁ x w a) * z (Roster.pull subset_union_left x)) =
      ∑ x : Words C R₀, ∑ a, Q₀ (R₁ x w a) * z (Roster.pull subset_union_left x) := by
  have he := project s hp v hI g l prior d W pad P K η w hi hw hP hK (fun y _ => z y)
    (fun _ _ _ _ => rfl) Placement.empty Q₀
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩ h₀
  simp only [map_sum,map_smul,smul_eq_mul] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

include hi hw hP hK h₁ h₀ in
theorem uncharged (z : Words C Z → ℝ) :
    (∑ x : Words C X₀, ∑ a, Q₀ (S₁ x w a) * z (Roster.pull subset_union_left x)) =
      Board.part g l η s.old prior d W Q₁ z (empty_packet H _) :=
  (unused s hp v hI g l prior d W pad P K η w hi hw hP hK Q₀ h₀ z).trans
    (Transmit.uncharged s hp v g l prior d W pad P K w η Q₀ h₁ h₀ hi hw z)

include hi hw hP hK h₁ h₀ in
theorem past (z : Words C B → ℝ)
    (R : Space F (v₀) r B →L[ℝ] ℝ) (hR : Reading η o Placement.empty R) :
    (∑ x : Words C X₀, ∑ a, Q₀ (S₁ x w a) * z (Roster.pull (old s v J I) x)) =
      ∑ b, R (prior b) * z b :=
  (uncharged s hp v hI g l prior d W pad P K η w hi hw hP hK Q₀ h₁ h₀
    (fun x => z (Roster.pull s.old x))).trans
    (Board.empty_part g l η s.old prior d W Q₁ _ R z h₁ hR hw (fun _ => rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
