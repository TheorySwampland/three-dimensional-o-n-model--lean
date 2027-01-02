module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Construct

/-! After rescaling, every old and new input moves by exactly one common homothety. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B X Y : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000
open Translation.Packet (packets mem_packets)
open Board (available)
open Register (Packet)
open Cluster (site)

variable {D : ι → Route} {E : Finset (Finset Site)}
    (he : Packet H E) {V : Finset Site}
variable [Fintype ι] [DecidableEq ι]
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}

local notation "S₁" => Input F u (r*(1/2+δ)) r (rows D he V)
local notation "S₂" => Sample F u (r*(1/2+δ)) r (rows D he V)
local notation "N₁" => Atom F u (r*(1/2+δ)) r ∘ rows D he V
variable (hB : B ⊆ X)
    (hd : E ∈ packets H (Board.available H X B))

local notation "E₀" => And.right (mem_packets.mp hd)
local notation "V₀" => Board.vacant X B E
local notation "D₀" => rows D E₀ V₀
local notation "D₁" => batch D E₀ V₀

omit [DecidableEq ι] in
theorem placed_next (x : Sample F u (v₀) r D) :
    placed g (D := fun i => (D i).next) x = (placed g (D := D) x).image (moved F m) := by
  ext j
  simp only [placed,spot_next,mem_biUnion,mem_univ,true_and,mem_image]
  exact ⟨fun ⟨i,z,hz,he⟩ => ⟨z,⟨i,hz⟩,he⟩,
    fun ⟨z,⟨i,hz⟩,he⟩ => ⟨i,z,hz,he⟩⟩

theorem step_graph (ha : Realized g η D a) (hx : Rebase.Inside m r δ B Y) :
    Realized g η (fun i => (D i).next)
      (fun z : Input F u (v₀) r D => Rebase.rise g η hx (a z)) := by
  refine ⟨ha.uses.move _ (fun _ => Rebase.tested g η hx),fun x => ?_⟩
  obtain ⟨y,hy,hn⟩ := ha.points x
  refine ⟨(Rebase.layout g hx).assemble (fun _ => y),?_,?_⟩
  · exact (congrArg (Rebase.rise g η hx) hy).trans (Rebase.rises g η hx y)
  rw [Action.placed,hn]
  exact (placed_next g (D := D) x).symm

def raised (hx : Rebase.Inside m r δ X Y) (a : Input F u (v₀) r D → Space F (v₀) r B)
    (x : Input F u (v₀) r (batch D (mem_packets.mp hd).2 (Board.vacant X B E))) :=
  Rebase.rise g η hx (grow g l η hB hd a x)

theorem realized_next (ha : Realized g η D a) (hx : Rebase.Inside m r δ X Y) :
    Realized g η D₁ (raised g l η hB hd hx a) :=
  step_graph g η (extend_graph g l η hB hd ha) hx

theorem blank [IsEmpty ι] (D : ι → Route) :
    Realized g η D (fun _ => Support.point η (Support.unit F (v₀) r ∅)) := by
  refine ⟨⟨fun _ _ _ => rfl,fun _ i => isEmptyElim i⟩,fun _ => ?_⟩
  refine ⟨_,rfl,?_⟩
  ext z
  simp [placed,Support.unit,Mark.Tree.nodes]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
