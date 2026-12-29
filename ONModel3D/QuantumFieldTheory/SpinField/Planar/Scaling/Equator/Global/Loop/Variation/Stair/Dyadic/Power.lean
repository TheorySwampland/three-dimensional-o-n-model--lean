module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Geometric
import Mathlib.Tactic.NormNum

/-! The exact ratio one half makes the sampled angles eligible for the transport window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open Set

variable {B : ℝ}

theorem dyadic_geometric (hB : B ∈ Ioc (0:ℝ) (1/16)) :
    Potential.Power.Geometric (dyadic B) B := by
  refine Potential.Power.geometric_of_ratio (dyadic_valid hB.1) (hB.2.trans (by norm_num))
    (by simp [dyadic]) (show (0:ℝ) < 1/2 by norm_num) (by norm_num) (fun k => ?_)
  simp only [dyadic,pow_succ,div_eq_mul_inv,mul_inv,one_mul]
  exact le_of_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
