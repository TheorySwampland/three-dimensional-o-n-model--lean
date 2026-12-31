module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take the midpoint of the original and reflected right inverses.
Both maps read back the required low coordinates exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V →L[ℝ] (Y → E)} {T : (X → E) →L[ℝ] V}
    {r : Z → X → ℝ} {s : Z → Y → ℝ} {P : Z → V ≃L[ℝ] V} {C : ℝ}

theorem middle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y : H} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(1/2 : ℝ) • (x+y)‖ ≤ B := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hx,hy,norm_add_le x y]

namespace Back

variable (d f : Back Q T r s P C)

def average : Back Q T r s P C where
  R := (1/2 : ℝ) • (d.R + f.R)
  right y := by
    simp only [_root_.smul_apply,_root_.add_apply,map_smul,map_add,
      d.right,f.right]
    rw [← two_smul ℝ,smul_smul]
    norm_num
  small := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.small) fun y => ?_
    rw [_root_.smul_apply,_root_.add_apply]
    exact middle (d.R.le_of_opNorm_le d.small y) (f.R.le_of_opNorm_le f.small y)
  lift := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.small) fun y => ?_
    rw [ContinuousLinearMap.comp_apply,_root_.smul_apply,
      _root_.add_apply,map_smul,map_add]
    exact middle ((T.comp d.R).le_of_opNorm_le d.lift y) ((T.comp f.R).le_of_opNorm_le f.lift y)
  weighted z := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans d.small) fun y => ?_
    rw [conjugate,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      _root_.smul_apply,_root_.add_apply,map_smul,map_add]
    exact middle (ContinuousLinearMap.le_of_opNorm_le _ (d.weighted z) y)
      (ContinuousLinearMap.le_of_opNorm_le _ (f.weighted z) y)
  localize z x := by
    simp only [_root_.smul_apply,_root_.add_apply,map_smul,map_add,
      d.localize,f.localize]

end Back

theorem Mirror.symmetric (m : Mirror Q T r s P) (d : Back Q T r s P C) (x : Y → E) :
    m.L ((d.average (m.reflected d)).R x) = (d.average (m.reflected d)).R (m.M x) := by
  change m.L ((1/2 : ℝ) • (d.R x + m.L (d.R (m.M x)))) =
    (1/2 : ℝ) • (d.R (m.M x) + m.L (d.R (m.M (m.M x))))
  rw [map_smul,map_add,m.left,m.right,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
