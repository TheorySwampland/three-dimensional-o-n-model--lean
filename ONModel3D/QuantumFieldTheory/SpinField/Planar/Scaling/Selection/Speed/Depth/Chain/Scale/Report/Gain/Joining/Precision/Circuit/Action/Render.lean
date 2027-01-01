module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading

/-! Record the exact graph of an assembled atomic input and extend its physical reading to arbitrary signed inputs. -/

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

abbrev Sample (F : Frame κ) (u v r : ℝ) (B : Finset Site) := ∀ i, Atom F u v r B i

def inject (x : Sample F u v r B) : Input F u v r B := fun i => point η i (x i)

def graph (x : Sample F u (r*(1/2+δ)) r B) : Port → Finset Item
  | .old => nodes (x .old : Fiber F (r*(1/2+δ)) r B).val
  | .group X => nodes (x (.group X) : Fiber F (r*(1/2+δ)) r X).val
  | .letter z => nodes (Placement.place (r • embed z) ⟨r,g.geometry.step⟩
    (x (.letter z) : Slot.Local F u).val)

def trace (f : Item → Item) (x : Sample F u (r*(1/2+δ)) r B) (S : Finset Port) :=
  (S.biUnion (graph g x)).image f

structure Rendered (f : Item → Item) (S : Finset Port)
    (a : Input F u (r*(1/2+δ)) r B → Space F w r X) : Prop where
  uses : Uses S a
  points : ∀ x, ∃ y : Fiber F w r X,
    a (inject η x) = Support.point η y ∧ nodes y.val = trace g f x S

variable {g η}

theorem Rendered.glue (ha : Rendered g η f S a) (hb : Rendered g η f R b)
    (hd : Disjoint S R) (h : RoomFor r w s v X Y Z) :
    Rendered g η f (S ∪ R) (fun z => h.glue η (a z) (b z)) := by
  refine ⟨join η h ha.uses hb.uses hd,fun x => ?_⟩
  obtain ⟨p,hp,he⟩ := ha.points x
  obtain ⟨q,hq,hg⟩ := hb.points x
  refine ⟨h.joined (p,q),by rw [hp,hq,h.point],?_⟩
  change nodes (Flow.join p.val q.val) = _
  rw [nodes_join,he,hg,trace,trace,trace,union_biUnion,image_union]

theorem Rendered.same {a' : Input F u (r*(1/2+δ)) r B → Space F w r X}
    (ha : Rendered g η f S a) (hb : Rendered g η f S a')
    {o : F.Tables} {O : Family} {T : Space F w r X →L[ℝ] ℝ}
    (hT : Reading η o O T) (hO : Separation F w r X O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (z : Input F u (r*(1/2+δ)) r B) :
    T (a z) = T (a' z) := by
  refine Action.compare η ha.uses hb.uses hT.tested hT.tested ?_ z
  intro x
  obtain ⟨p,hp,he⟩ := ha.points x
  obtain ⟨q,hq,hg⟩ := hb.points x
  change T (a (inject η x)) = T (a' (inject η x))
  rw [hp,hq]
  exact hT.permute g.protect hi hO p q (he.trans hg.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
