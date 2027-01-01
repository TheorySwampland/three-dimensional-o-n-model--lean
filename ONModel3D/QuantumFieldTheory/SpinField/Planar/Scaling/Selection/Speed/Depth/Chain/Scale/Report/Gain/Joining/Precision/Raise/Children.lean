module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Child

/-! Precisely the read positions left free after placing the original activated packet. -/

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
open Calibration.Parent (address Entries)
open Letter.Period.Magnetic.Packing (Grid)
open UniqueCFT.Report (Law)
open Slot (Mass)
open Lift (Vacant)
variable (J : Finset (Grid m))

def children (Y : Finset Site) (V : Finset (Finset Site)) :=
  Y.biUnion (fun y => J.image (address y)) \ support V

theorem child_free (Y : Finset Site) (V : Finset (Finset Site)) :
    Disjoint (support V) (children J Y V) :=
  disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

theorem child_cover (Y : Finset Site) (V : Finset (Finset Site)) :
    Covered m Y (children J Y V) := by
  intro x hx
  obtain ⟨y,hy,hi⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact ⟨y,hy,Stress.Fixed.Construction.Mesh.Root.Block.mem_tile.mpr
    ((Bundle.lattice m).same i y)⟩

theorem child_used {y : Site} (hy : y ∈ Y) {i : Grid m} (hi : i ∈ J)
    (ho : address y i ∉ support V) :
    address y i ∈ children J Y V :=
  mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨i,hi,rfl⟩⟩,ho⟩

theorem child_single (y : Site) (i : Grid m) :
    children J {y} (Cluster.child y i) = (J.image (address y)).erase (address y i) := by
  rw [children,singleton_biUnion,Register.support,Cluster.child,singleton_biUnion,
    id_eq,Finset.sdiff_singleton_eq_erase]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
