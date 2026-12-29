module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (block block_union)
open Project Assembly

variable {ι : Type} [DecidableEq ι] (Y Z : ι → Region)

/-- Single-hole matrix sequence on the actual finite layer. -/
def localOp (j : ι) : Ultra.operators Wave.Layer :=
  ⟨fun p => T (Patch.total p) ((cut Y Z p).Y j)
      (single (law p) ((cut Y Z p).hy j) ((cut Y Z p).hz j)),
    1,fun p => (cut Y Z p).single_norm (law p) j⟩

def joint (S : Finset ι) : Ultra.operators Wave.Layer :=
  ⟨fun p => (cut Y Z p).projection (law p) S,
    1,fun p => (cut Y Z p).projection_norm (law p) S⟩

omit [DecidableEq ι] in
theorem localOp_norm (j : ι) (p : Index) : ‖(localOp Y Z j).val p‖ ≤ 1 :=
  (cut Y Z p).single_norm (law p) j

theorem joint_norm (S : Finset ι) (p : Index) : ‖(joint Y Z S).val p‖ ≤ 1 :=
  (cut Y Z p).projection_norm (law p) S

theorem joint_empty (p : Index) : (joint Y Z ∅).val p = 1 :=
  (cut Y Z p).projection_empty (law p)

theorem joint_insert {j : ι} {S : Finset ι} (hj : j ∉ S) (p : Index) :
    (joint Y Z (insert j S)).val p = (localOp Y Z j).val p * (joint Y Z S).val p :=
  (cut Y Z p).projection_insert (law p) hj

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) (hd : ∀ᶠ i in U, separated Y Z i)

include hv hd in
omit [DecidableEq ι] in
theorem localOp_on [Finite ι] (j : ι) : Wave.On V (patch (Y j) (Z j)) (localOp Y Z j) := by
  filter_upwards [(eventually_fits Y Z hd).filter_mono hv] with p hp
  have he : (patch (Y j) (Z j)).bits p = (cut Y Z p).Y j ∪ (cut Y Z p).Z j := by
    rw [cut_Y hp,cut_Z hp,← block_union]
    rfl
  change ∃ hs : (patch (Y j) (Z j)).bits p ⊆ Patch.total p,
    ∃ x : Matrix (UniqueCFT.Entropy.Pattern ((patch (Y j) (Z j)).bits p))
      (UniqueCFT.Entropy.Pattern ((patch (Y j) (Z j)).bits p)) ℂ,
      (localOp Y Z j).val p = Wave.onRegion hs x
  rw [he]
  exact ⟨_,_,single_local (law p) ((cut Y Z p).hy j) ((cut Y Z p).hz j) ((cut Y Z p).hd j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
