module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move

/-! Represent the initial graph by the original half-cell input at each site. Regrouping a fixed realization is exact against slot-price symmetric readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

def pieces (r : ℝ) (x : Site → Fiber F (r/2) r {0}) (i : Site) :=
  nodes (Start.relocate i (x i)).val

def Arranged (η : Wide) (p : Site → Space F (r/2) r {0}) (a : Space F u r X) : Prop :=
  ∃ f : (Site → Space F (r/2) r {0}) → Space F u r X,
    Uses (P := fun _ : Site => Fiber F (r/2) r {0}) X f ∧ f p = a ∧
    ∀ x : Site → Fiber F (r/2) r {0}, ∃ y : Fiber F u r X,
      f (fun i => Support.point η (x i)) = Support.point η y ∧
      nodes y.val = X.biUnion (pieces r x)

theorem Arranged.same {b : Space F u r X} (ha : Arranged η p a) (hb : Arranged η p b) :
    Same η a b := by
  obtain ⟨f,hf,rfl,hf'⟩ := ha
  obtain ⟨g,hg,rfl,hg'⟩ := hb
  refine Origin.same η fun T ht hp => ?_
  refine Action.read (P := fun _ : Site => Fiber F (r/2) r {0})
    (fun _ => Support.unit F (r/2) r {0}) (fun _ => Support.point η)
    (fun _ _ _ => Parent.on_points η) hf hg ht ht ?_ p
  intro x
  obtain ⟨a,ha,he⟩ := hf' x
  obtain ⟨b,hb,hg⟩ := hg' x
  rw [ha,hb]
  exact hp a b (he.trans hg.symm)

theorem Arranged.congr (ha : Arranged η p a) (he : ∀ i ∈ X, p i = q i) :
    Arranged η q a := by
  obtain ⟨f,hf,ha,he'⟩ := ha
  exact ⟨f,hf,(hf.only p q he).symm.trans ha,he'⟩

theorem Arranged.glue (ha : Arranged η p a) (hb : Arranged η p b)
    (hd : Disjoint X Y) (he : X ∪ Y = Z) (h : RoomFor r u v w X Y Z) :
    Arranged η p (h.glue η a b) := by
  subst Z
  obtain ⟨f,hf,rfl,hf'⟩ := ha
  obtain ⟨g,hg,rfl,hg'⟩ := hb
  refine ⟨fun z => h.glue η (f z) (g z),(hf.product hg hd).move (h.fuse η)
    (fun _ => h.tested η),rfl,fun z => ?_⟩
  obtain ⟨x,hx,he⟩ := hf' z
  obtain ⟨y,hy,hd⟩ := hg' z
  refine ⟨h.joined (x,y),by dsimp only; rw [hx,hy,h.point],?_⟩
  change nodes (Flow.join x.val y.val) = _
  rw [nodes_join,he,hd,union_biUnion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
