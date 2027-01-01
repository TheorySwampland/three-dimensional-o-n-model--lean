module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Seed

/-! Singletons in a parent block form a row indexed by the child
digits. The shift to the local carrier precedes the joint signed
action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow
open Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3 digit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open Symmetry (letter)
open Symmetry.Cube (action)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r t q : ℝ} {m : ℕ}

def address (z : Site) (i : ↥(box m)) := width m • z + i.val

def children (m : ℕ) (d : Entries A F u r) (z : Site) : Children A (Mass F u) m :=
  fun i => cell d (address z i)

variable [Fintype A] {β : Group3 →* Equiv.Perm A}
    (d : Entries A F u r) (z : Site)

theorem child_bound {D : Finset (Finset Site)}
    (ho : Precision.Fast.On q D d t) (ht : 0 ≤ t)
    (hz : ∀ x, {x} ∉ D → d {x} = 0) (i : ↥(box m)) :
    size (children m d z i) ≤ t := by
  by_cases h : {address z i} ∈ D
  · exact cell_le d _ ho h
  exact (cell_cost d (address z i)).trans (by simp [size,hz _ h,ht])

omit [Fintype A] in
theorem child_fixed
    (hf : ∀ g i, letter β action g (cell d (address z (digit g.1 m i))) = cell d (address z i)) :
    Symmetry.Fixed β action (children m d z) :=
  fun g => funext (hf g)

omit [Fintype A] in
theorem flat_fixed (x : Site)
    (hf : ∀ g, letter β action g (cell d x) = cell d x)
    (hs : ∀ i : ↥(box m), cell d (address z i) = cell d x) :
    Symmetry.Fixed β action (children m d z) := by
  refine child_fixed d z fun g i => ?_
  rw [hs,hs,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
