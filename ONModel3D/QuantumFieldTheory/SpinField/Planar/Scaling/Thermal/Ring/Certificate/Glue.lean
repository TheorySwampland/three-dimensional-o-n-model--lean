module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face.Definition

/-! Identify the two expanded roots with the inner box and the whole
outer layer, retaining all lattice bonds of the containing volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open StatisticalMechanics PhaseDiagram NonGaussian

variable {K R : ℕ} {β : ℝ}

theorem collapse_eq (hK : 4 ≤ K) (hR : 1 ≤ R) (x : ↥(box (K*R))) :
    collapse K R x.val = Patch.root (Face.inner K R) (Face.outer K R) x := by
  simp only [Patch.root, Face.mem_inner, Face.mem_outer]
  split
  · exact collapse_inner hK hR ‹_›
  · rename_i hx
    split
    · exact collapse_outer hK hR ‹_›
    · rename_i hy
      have hy' := not_not.mp hy
      have hlow : ¬ ‖x.val‖ ≤ (R:ℝ) := fun h => hx
        (Critical.mem_box_norm.mpr (h.trans (Nat.cast_le.mpr (by omega))))
      have hhigh : ‖x.val‖ < (K:ℝ) * R := by
        rw [← Nat.cast_mul]
        exact (Critical.mem_box_norm.mp hy').trans_lt (Nat.cast_lt.mpr
          ((Nat.sub_le _ 1).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hR)))
      rw [collapse, Endpoint.root, ite_eq_right hlow, dite_eq_left hhigh, enlarge,
        ite_eq_right hx, ite_eq_left hy']

theorem homogeneous_eq (hK : 4 ≤ K) (hR : 1 ≤ R) (hβ : 0 ≤ β) :
    homogeneous K R β 1 =
      Patch.τ (Bridge.freeGraph hβ (box (K*R))) (Face.inner K R) (Face.outer K R) := by
  let g := Bridge.freeGraph hβ (box (K*R))
  have he : (fun e : ↥(XY.Current.internalBonds (box (K*R))) =>
      XY.evaluation (collapse K R e.val.1) / XY.evaluation (collapse K R (target e.val))) =
      (identify g (Patch.root (Face.inner K R) (Face.outer K R))).charge := by
    funext e
    change XY.evaluation (collapse K R (g.left e).val) /
      XY.evaluation (collapse K R (g.right e).val) = _
    rw [collapse_eq hK hR, collapse_eq hK hR]
    rfl
  rw [homogeneous, pow_one, he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
