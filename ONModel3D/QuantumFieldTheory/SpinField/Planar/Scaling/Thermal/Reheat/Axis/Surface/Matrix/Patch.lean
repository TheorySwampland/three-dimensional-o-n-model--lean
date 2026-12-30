module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample

/-! Joint density matrices of disjoint planar observations and the
change of coordinates from a two-patch vector to the row vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Patch

open Filter Matrix UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Light

variable (b : ℕ → Length.Band) (A B : Light.Patch)

def joint (p : Index) :
    Matrix (A.space p × (A.remove B).space p) (A.space p × (A.remove B).space p) ℝ :=
  Mutual.finiteJoint (Equator.Plane.data (sample (b p.1) p.2.1)) (Light.Patch.total p)
    (A.disjoint_bits B p)

theorem positive (p : Index) : (joint b A B p).PosSemidef :=
  Mutual.finiteJoint_posSemidef _ _ _

theorem normalized (p : Index) : (joint b A B p).trace = 1 :=
  Mutual.trace_finiteJoint _ _ _

def cost (p : Index) : ℝ := Mutual.info (joint b A B p)

def array (p : Index) :
    Matrix (A.space p × (A.remove B).space p) (A.extra B p) ℝ :=
  Wave.array (Equator.Plane.data (sample (b p.1) p.2.1)) (Light.Patch.total p) (A.disjoint_bits B p)

theorem joint_eq_array (p : Index) :
    joint b A B p = array b A B p * (array b A B p)ᵀ :=
  Wave.joint_eq_array _ _ _

theorem array_trace (p : Index) : (array b A B p * (array b A B p)ᵀ).trace = 1 := by
  rw [← joint_eq_array,normalized]

theorem coords_vacuum {U : Ultrafilter Index}
    (h : ∀ᶠ p : Index in U, A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1) :
    (Wave.coords A B h).unitary (Ultra.vector U (Wave.vacuum (array b A B) (array_trace b A B))) =
      Ultra.vector U (state b) := by
  rw [Wave.Chart.unitary_vector]
  apply Ultra.vector_eq
  filter_upwards [h] with p hp
  rw [Wave.Chart.push_apply _ _ hp]
  exact Wave.permute_array _ (A.disjoint_bits B p) (A.fits B hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Patch
end
