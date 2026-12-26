module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Limit

/-! Use the common table of spin coefficients, including the convention
at repeated points of the same sign. At separated positions this is the
ordinary spatial limit along the full sequence of dyadic meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Basic
open scoped Topology ComplexConjugate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

def spin (ν : State) (z : UnitFn) : Basic.Spin :=
  fun u => (Cloud.joint ν z u.1.toList u.2.toList : ℂ)

theorem lists (u : Marks) : ∃ P N : List (Point 2), u = (↑P, ↑N) :=
  ⟨u.1.toList, u.2.toList, by rw [Multiset.coe_toList, Multiset.coe_toList]⟩

theorem spin_lists (ν : State) (z : UnitFn) (P N : List (Point 2)) :
    spin ν z (↑P, ↑N) = (Cloud.joint ν z P N : ℂ) := by
  unfold spin
  exact congrArg Complex.ofReal (Cloud.joint_perm ν z
    (Multiset.coe_eq_coe.mp (Multiset.coe_toList _))
    (Multiset.coe_eq_coe.mp (Multiset.coe_toList _)))

theorem spin_list (h : Magnetic ν S z μ Δ) {P N : List (Point 2)}
    (hi : (P ++ N).Nodup) : spin ν z (↑P, ↑N) = (Spot.list ν z P N : ℂ) := by
  rw [spin_lists, Cloud.joint_of_nodup h.toInput h.grid hi]

theorem lists_nodup {P N : List (Point 2)} :
    (support (↑P,↑N)).Nodup ↔ (P ++ N).Nodup := by
  rw [support, Multiset.coe_add, Multiset.coe_nodup]

theorem spin_push (h : Magnetic ν S z μ Δ) {P N : List (Point 2)}
    (hi : (P ++ N).Nodup) {f : Point 2 → Point 2} (hf : Function.Injective f) :
    spin ν z (move f (↑P, ↑N)) = (Spot.list ν z (P.map f) (N.map f) : ℂ) := by
  simp only [move, Multiset.map_coe]
  apply spin_list h
  rw [← List.map_append]
  exact hi.map hf

theorem spin_re (ν : State) (z : UnitFn) (u : Marks) :
    ((spin ν z u).re : ℂ) = spin ν z u := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
end
