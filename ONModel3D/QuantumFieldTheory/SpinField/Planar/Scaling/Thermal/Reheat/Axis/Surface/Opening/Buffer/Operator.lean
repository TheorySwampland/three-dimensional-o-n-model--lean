module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Frame

/-! A single buffered hole and a finite family of holes are filled
using conditional projections for the temperature of the current row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (block block_union)
open Recovery.Plane.Hole
open Recovery.Plane.Hole.Layer (Region cut holes separated patch cut_union cut_union_Z
  cut_Y cut_Z eventually_fits)
open Recovery.Plane.Hole.Project Recovery.Plane.Hole.Assembly
open scoped Topology

variable (β : ℕ → Band)

def row (p : Index) := Equator.Plane.data (Surface.sample (β p.1) p.2.1)

variable {ι : Type} [DecidableEq ι] (Y Z : ι → Region)

/-- Single-hole matrix sequence on the actual finite layer. -/
def localOp (j : ι) : Ultra.operators Wave.Layer :=
  ⟨fun p => T (Patch.total p) ((cut Y Z p).Y j)
      (single (row β p) ((cut Y Z p).hy j) ((cut Y Z p).hz j)),
    1,fun p => (cut Y Z p).single_norm (row β p) j⟩

def joint (S : Finset ι) : Ultra.operators Wave.Layer :=
  ⟨fun p => (cut Y Z p).projection (row β p) S,
    1,fun p => (cut Y Z p).projection_norm (row β p) S⟩

omit [DecidableEq ι] in
theorem localOp_norm (j : ι) (p : Index) : ‖(localOp β Y Z j).val p‖ ≤ 1 :=
  (cut Y Z p).single_norm (row β p) j

theorem joint_norm (S : Finset ι) (p : Index) : ‖(joint β Y Z S).val p‖ ≤ 1 :=
  (cut Y Z p).projection_norm (row β p) S

theorem joint_empty (p : Index) : (joint β Y Z ∅).val p = 1 :=
  (cut Y Z p).projection_empty (row β p)

theorem joint_insert {j : ι} {S : Finset ι} (hj : j ∉ S) (p : Index) :
    (joint β Y Z (insert j S)).val p = (localOp β Y Z j).val p * (joint β Y Z S).val p :=
  (cut Y Z p).projection_insert (row β p) hj

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) (hd : ∀ᶠ i in U, separated Y Z i)

include hv hd in
omit [DecidableEq ι] in
theorem localOp_on [Finite ι] (j : ι) : Wave.On V (patch (Y j) (Z j)) (localOp β Y Z j) := by
  filter_upwards [(eventually_fits Y Z hd).filter_mono hv] with p hp
  have he : (patch (Y j) (Z j)).bits p = (cut Y Z p).Y j ∪ (cut Y Z p).Z j := by
    rw [cut_Y hp,cut_Z hp,← block_union]
    rfl
  change ∃ hs : (patch (Y j) (Z j)).bits p ⊆ Patch.total p,
    ∃ x : Matrix (UniqueCFT.Entropy.Pattern ((patch (Y j) (Z j)).bits p))
      (UniqueCFT.Entropy.Pattern ((patch (Y j) (Z j)).bits p)) ℂ,
      (localOp β Y Z j).val p = Wave.onRegion hs x
  rw [he]
  exact ⟨_,_,single_local (row β p) ((cut Y Z p).hy j) ((cut Y Z p).hz j) ((cut Y Z p).hd j)⟩

include hv hd in
theorem joint_on [Finite ι] (S : Finset ι) :
    Wave.On V (patch (holes Y S) (holes Z S)) (joint β Y Z S) := by
  filter_upwards [(eventually_fits Y Z hd).filter_mono hv] with p hp
  let A := patch (holes Y S) (holes Z S)
  have he : A.bits p = S.biUnion (cut Y Z p).Y ∪ S.biUnion (cut Y Z p).Z := by
    rw [cut_union hp,cut_union_Z Y Z hp,← block_union]
    rfl
  change ∃ hs : A.bits p ⊆ Patch.total p,
    ∃ x : Matrix (UniqueCFT.Entropy.Pattern (A.bits p)) (UniqueCFT.Entropy.Pattern (A.bits p)) ℂ,
      (joint β Y Z S).val p = Wave.onRegion hs x
  rw [he]
  exact (cut Y Z p).supported (row β p) S

variable {j : ι} {S : Finset ι}

theorem commute (hj : j ∉ S) (p : Light.Index) :
    Commute ((localOp β Y Z j).val p) ((joint β Y Z S).val p) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [joint_empty]
    exact Commute.one_right _
  | @insert k S hk ih =>
    have h : j ≠ k ∧ j ∉ S := by simpa only [mem_insert,not_or] using hj
    have hk' : k ∉ insert j S := by simp [Ne.symm h.1,hk]
    change _ * _ = _ * _
    rw [← joint_insert β Y Z hj, Finset.insert_comm, joint_insert β Y Z hk', joint_insert β Y Z h.2,
      (ih h.2).eq, joint_insert β Y Z hk, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
