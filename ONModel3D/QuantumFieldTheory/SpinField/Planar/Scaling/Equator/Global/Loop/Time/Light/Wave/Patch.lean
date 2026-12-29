module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Patch

/-! Every pair of finite patches in the plane has the same vacuum
after changing coordinates. The unused labels include every other bit
of the box at the prescribed digit cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter Matrix UniqueCFT.Entropy

namespace Patch

variable (A B : Patch)

abbrev bits (A : Patch) (p : Index) := Plane.block p.2.2 (A p.1 p.2.1)
abbrev total (p : Index) := Plane.block p.2.2 (Plane.layer p.2.1)
abbrev extra (A B : Patch) (p : Index) :=
  UniqueCFT.Entropy.Pattern (total p \ (A.bits p ∪ (A.remove B).bits p))

theorem disjoint_bits (p : Index) : Disjoint (A.bits p) ((A.remove B).bits p) :=
  Plane.block_disjoint _ disjoint_sdiff_self_right

theorem fits {p : Index} (h : A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Plane.layer p.2.1) :
    A.bits p ∪ (A.remove B).bits p ⊆ total p := by
  rw [bits, bits, ← Plane.block_union, remove, Finset.union_sdiff_self_eq_union]
  exact Plane.block_mono le_rfl h

def array (p : Index) :
    Matrix (A.space p × (A.remove B).space p) (A.extra B p) ℝ :=
  Wave.array (Plane.data (Plane.sample p.2.1)) (total p) (A.disjoint_bits B p)

theorem joint_eq_array (p : Index) :
    A.joint B p = A.array B p * (A.array B p)ᵀ :=
  Wave.joint_eq_array (Plane.data (Plane.sample p.2.1)) (total p) (A.disjoint_bits B p)

theorem array_trace (p : Index) : (A.array B p * (A.array B p)ᵀ).trace = 1 := by
  rw [← joint_eq_array, normalized]

end Patch

namespace Wave

abbrev Layer (p : Index) := EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern (Patch.total p))

def state : Ultra.sections Layer :=
  ⟨fun p => full (Plane.data (Plane.sample p.2.1)) (Patch.total p),
    1, fun _ => (norm_full _ _).le⟩

theorem norm_state (U : Ultrafilter Index) : ‖Ultra.vector U state‖ = 1 :=
  tendsto_nhds_unique (Ultra.norm_vector U state)
    (tendsto_const_nhds.congr fun _ => (norm_full _ _).symm)

variable {U : Ultrafilter Index} (A B : Patch)
    (h : ∀ᶠ p : Index in U, A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Plane.layer p.2.1)

def coords : Chart U (Family A.space (A.remove B).space (A.extra B)) Layer :=
  ⟨_, h, fun p hp => permute (A.disjoint_bits B p) (A.fits B hp)⟩

theorem coords_vacuum :
    (coords A B h).unitary (Ultra.vector U (vacuum (A.array B) (A.array_trace B))) =
      Ultra.vector U state := by
  rw [Chart.unitary_vector]
  apply Ultra.vector_eq
  filter_upwards [h] with p hp
  rw [Chart.push_apply _ _ hp]
  exact permute_array _ (A.disjoint_bits B p) (A.fits B hp)

end Wave
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
