module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Turn
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Pole
import Mathlib.Tactic

/-! The transverse action is the restriction of the ambient orthogonal matrix, also on nonunit inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

theorem rotate_restrict (g : H N) (v : Fin N → ℝ) :
    rotate g (fun i => v i) = fun i => (g.val.val *ᵥ v) i.val := by
  let _ : Unique {i : Fin N // ¬0 < i} :=
    ⟨⟨⟨0, lt_irrefl _⟩⟩, fun i => Subtype.ext (le_antisymm (le_of_not_gt i.property)
      (Fin.zero_le _))⟩
  funext i
  change _ = ∑ j : Fin N, g.val.val i j * v j
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < i),
    Fintype.sum_unique (ι := {i : Fin N // ¬0 < i})]
  change _ = _ + g.val.val i 0 * v 0
  rw [col_zero, ite_eq_right i.property.ne', zero_mul, add_zero]
  rfl

theorem rotate_space (g : H N) (v : SpinSpace N) :
    rotate g (fun i => v i) = fun i => Vacuum.orthogonal g.val v i.val :=
  rotate_restrict g (fun j => v j)

theorem rotate_smul (g : H N) (t : ℝ) (v : Field N) :
    rotate g (t • v) = t • rotate g v :=
  Matrix.mulVec_smul _ _ _

theorem continuous_rotate_pair (N : ℕ+) :
    Continuous (fun p : H N × Field N => rotate p.1 p.2) := by
  refine continuous_pi fun i => ?_
  simp only [rotate, Mehler.transverse, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact continuous_finsetSum _ fun j _ =>
    ((Degree.continuous_coordinate i.val j.val).comp
      (continuous_subtypeVal.comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
