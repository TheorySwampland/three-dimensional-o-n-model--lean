module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Power
import Mathlib.Tactic

/-! The stabilizer acts on the original polarization space and preserves every mode symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

theorem rotate_mem (g : H N) (v : Tensor N (Slot a)) (hv : v ∈ polarization N a) :
    rotate g.val v ∈ polarization N a := by
  constructor
  · rintro i ⟨t, ht⟩
    rw [Degree.rotate_apply]
    apply sum_eq_zero
    intro j _
    by_cases hj : j t = 0
    · rw [hv.1 j ⟨t, hj⟩, mul_zero]
    refine mul_eq_zero_of_left (prod_eq_zero (mem_univ t) ?_) _
    rw [ht, row_zero, ite_eq_right hj, Complex.ofReal_zero]
  · exact change_mem (Matrix.of fun i j => (g.val.val i j : ℂ)) v hv.2

/-- Separate symmetric powers of the transverse action, realized in tensor coordinates. -/
def V (N : ℕ+) (a : Occupation) : Representation ℂ (H N) (polarization N a) where
  toFun g := (Degree.operator g.val).restrict (rotate_mem g)
  map_one' := LinearMap.ext fun v => Subtype.ext (Degree.rotate_one v.val)
  map_mul' g h := LinearMap.ext fun v => Subtype.ext (Degree.rotate_mul g.val h.val v.val)

theorem V_apply (g : H N) (v : polarization N a) : (V N a g v).val = rotate g.val v.val := rfl

theorem continuous_V (v : polarization N a) : Continuous (fun g => V N a g v) := by
  have hv : Continuous (fun g : H N => rotate g.val v.val) := by
    refine continuous_pi fun i => ?_
    simp only [Degree.rotate_apply]
    exact continuous_finsetSum _ fun j _ =>
      ((Degree.continuous_entry i j).comp continuous_subtypeVal).mul continuous_const
  exact hv.subtype_mk fun g => rotate_mem g v.val v.property

def character (a : Occupation) (g : H N) : ℂ := LinearMap.trace ℂ _ (V N a g)

theorem continuous_character (N : ℕ+) (a : Occupation) :
    Continuous (fun g : H N => character a g) := by
  let b := Module.finBasis ℂ (polarization N a)
  simp only [character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  exact continuous_finsetSum _ fun i _ =>
    (b.coord i).continuous_of_finiteDimensional.comp (continuous_V (b i))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
