module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Render
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Clear

/-! Unobserved letters sum to the vacuum before contraction. Only the remaining slots contribute nodes, as in the restricted packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Exterior (Reading Separation)
open Initial.Place (Invariant act)
variable {S R : Finset Port} {f : Item → Item}
    {a : Input F u (r*(1/2+δ)) r B → Space F w r X}
    {b : Input F u (r*(1/2+δ)) r B → Space F s r Y}

def mute (D : Finset Port) (x : Sample F u v r B) : Sample F u v r B :=
  fun i => if i ∈ D then base F u v r B i else x i

def silenced (D : Finset Port) (z : Input F u v r B) :=
  reset D (inject η (base F u v r B)) z

theorem inject_mute (D : Finset Port) (x : Sample F u v r B) :
    inject η (mute D x) = silenced η D (inject η x) := by
  funext i
  by_cases hi : i ∈ D <;> simp [inject,silenced,reset,mute,hi]

theorem blank (i : Port) : graph g (base F u (v₀) r B) i = ∅ := by
  cases i with
  | old =>
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j,_⟩ := mem_nodes.mp hx
    exact Fin.elim0 j
  | group Y =>
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j,_⟩ := mem_nodes.mp hx
    exact Fin.elim0 j
  | letter z =>
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j,_⟩ := mem_nodes.mp hx
    exact Fin.elim0 j

theorem muted_graph (D : Finset Port) (x : Sample F u (v₀) r B) (i : Port) :
    graph g (mute D x) i = if i ∈ D then ∅ else graph g x i := by
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi,← blank g (B := B) i]
    cases i <;> simp only [graph,mute,ite_eq_left hi]
  rw [ite_eq_right hi]
  cases i <;> simp only [graph,mute,ite_eq_right hi]

theorem muted_trace (S D : Finset Port) (x : Sample F u (v₀) r B) :
    trace g f (mute D x) S = trace g f x (S \ D) := by
  refine congrArg (Finset.image f) ?_
  ext y
  rw [mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [muted_graph] at h
    by_cases hn : i ∈ D
    · rw [ite_eq_left hn] at h
      exact (notMem_empty _ h).elim
    rw [ite_eq_right hn] at h
    exact ⟨i,mem_sdiff.mpr ⟨hi,hn⟩,h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨i,(mem_sdiff.mp hi).1,by rwa [muted_graph,ite_eq_right (mem_sdiff.mp hi).2]⟩

variable {g η}

theorem Rendered.mute (ha : Rendered g η f S a) (D : Finset Port) :
    Rendered g η f (S \ D) (fun z => a (silenced η D z)) := by
  refine ⟨ha.uses.reset _ _,fun x => ?_⟩
  obtain ⟨y,hy,hz⟩ := ha.points (Action.mute D x)
  rw [inject_mute] at hy
  exact ⟨y,hy,hz.trans (muted_trace g S D x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
