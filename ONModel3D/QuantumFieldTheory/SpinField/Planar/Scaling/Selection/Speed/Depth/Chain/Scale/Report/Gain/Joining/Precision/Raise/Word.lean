module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Children

/-! Read an actual private word, including the unique occupied child in a singleton component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Recovery.Letter (Word)
open Register (support)
variable {A : Type} {B : Finset Site} (h : Packet H D) (a₀ : A) (x : Record A h B)

def word (y : Site) : Word A m :=
  fun i => lookup h a₀ x (width m • y + i.val)

theorem word_idle (y : Site) (i : ↥(box m)) (hi : width m • y + i.val ∈ B) :
    word h a₀ x y i = x.2 (B.equivFin ⟨_,hi⟩) :=
  lookup_idle h a₀ x hi

theorem word_occupied (hd : Disjoint (support D) B)
    (y : Site) (i : ↥(box m)) (j : Fin D.card) (hi : width m • y + i.val ∈ Cluster.site h j) :
    word h a₀ x y i = x.1 j ⟨_,hi⟩ :=
  lookup_occupied h a₀ x hd j hi

theorem word_else (y : Site) (i : ↥(box m)) (hi : width m • y + i.val ∉ support D)
    (hb : width m • y + i.val ∉ B) : word h a₀ x y i = a₀ :=
  lookup_other h a₀ x hi hb

theorem site_child (y : Site) (i : ↥(box m)) (h : Packet H (Cluster.child y i))
    (j : Fin (Cluster.child y i).card) :
    Cluster.site h j = {width m • y + i.val} := mem_singleton.mp (h.enumerate j).property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
