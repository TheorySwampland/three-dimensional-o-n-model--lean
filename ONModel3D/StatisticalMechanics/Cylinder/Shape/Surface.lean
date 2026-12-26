module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Screen
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! The reciprocal cube is summable in the two transverse directions, uniformly dominating the image contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem length_pos (k : Mode) : 0 < Energy.length k :=
  zero_lt_one.trans_le (Energy.length_ge k)

theorem summable_cube :
    Summable (fun k : Mode => 1 / (Energy.length k)^3) := by
  have hs := EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < (↑(3 : ℕ) : ℝ))
  refine (hs.subtype (fun k : Momentum => k ≠ 0)).of_nonneg_of_le
    (fun k => by have := length_pos k; positivity) ?_
  intro k
  have hk : ‖k.val‖ ≤ Energy.length k := by
    refine (pi_norm_le_iff_of_nonneg (Energy.length_nonneg k)).mpr fun i => ?_
    rw [Int.norm_eq_abs]
    exact Energy.abs_coord_le k i
  have he := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr k.property) hk
    (show -(↑(3 : ℕ) : ℝ) ≤ 0 by norm_num)
  rw [Real.rpow_neg (Energy.length_nonneg k), Real.rpow_natCast] at he
  rw [one_div]
  exact he

theorem axial_norm (t : ℝ) (k : Mode) :
    ‖axial t k‖ ≤ 1 / (Energy.length k)^3 := by
  have hl := length_pos k
  unfold axial
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    ((div_le_one (Real.exp_pos _)).mpr (by rw [add_comm]; exact Real.add_one_le_exp _))
    (by positivity)

theorem summable_axial (t : ℝ) : Summable (axial t) :=
  Summable.of_norm_bounded summable_cube (axial_norm t)

theorem surface_limit : Tendsto surface (𝓝[>] 0) (𝓝 cStar) := by
  unfold surface cStar
  refine Tendsto.const_mul _ (tendsto_tsum_of_dominated_convergence (f := axial) summable_cube
    (fun k => ?_) (.of_forall axial_norm))
  have h : Continuous (fun t => axial t k) := by unfold axial; fun_prop
  simpa only [axial, Real.sqrt_zero, mul_zero, add_zero, neg_zero, Real.exp_zero, one_mul] using
    h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
