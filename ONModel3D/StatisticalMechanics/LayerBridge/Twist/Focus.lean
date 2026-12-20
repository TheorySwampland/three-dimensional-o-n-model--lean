module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin
public import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import Mathlib.Tactic.Linarith

/-! Positive trigonometric kernels concentrating on prescribed angles.
Only the observed coordinates are fixed in the limit, as in
ising-ii/annulus/twist.md, lines 84–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory PhaseDiagram
open scoped Topology

variable {I : Type} (S : Finset I) (a : I → Circle)

def kernel (n : ℕ) (z : I → Circle) : ℝ :=
  ∏ i ∈ S, (2 + XY.re (z i / a i)) ^ n

theorem continuous_kernel (n : ℕ) : Continuous (kernel S a n) :=
  continuous_finsetProd _ fun i _ => (continuous_const.add
    (XY.continuous_re.comp ((continuous_apply i).div' continuous_const))).pow n

private theorem re_bounds (u : Circle) : -1 ≤ XY.re u ∧ XY.re u ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u))

private theorem factor_pos (u : Circle) : 0 < 2 + XY.re u := by
  linarith [(re_bounds u).1]

theorem kernel_pos (n : ℕ) (z : I → Circle) : 0 < kernel S a n z :=
  Finset.prod_pos fun _ _ => pow_pos (factor_pos _) _

private theorem factor_max (u v : Circle) :
    Real.log (2 + XY.re (u / v)) ≤ Real.log (2 + XY.re (v / v)) := by
  apply Real.log_le_log (factor_pos _)
  rw [div_self', show XY.re 1 = 1 by simp [XY.re]]
  exact add_le_add_right (re_bounds _).2 _

private theorem eq_of_factor_max {u v : Circle}
    (h : Real.log (2 + XY.re (u / v)) = Real.log (2 + XY.re (v / v))) : u = v := by
  have he := add_left_cancel (Real.log_injOn_pos (factor_pos _) (factor_pos _) h)
  rw [div_self', show XY.re 1 = 1 by simp [XY.re]] at he
  apply div_eq_one.mp
  apply Circle.ext
  rw [Circle.coe_one]
  apply Complex.ext
  · exact he
  · apply Complex.abs_re_eq_norm.mp
    rw [Circle.norm_coe, show ((u / v : Circle) : ℂ).re = 1 from he, abs_one]

private def field (z : I → Circle) := ∑ i ∈ S, Real.log (2 + XY.re (z i / a i))

private theorem continuous_field : Continuous (field S a) :=
  continuous_finsetSum _ fun i _ => (continuous_const.add
    (XY.continuous_re.comp ((continuous_apply i).div' continuous_const))).log
      (fun _ => (factor_pos _).ne')

private theorem exp_field (n : ℕ) (z : I → Circle) :
    Real.exp ((n : ℝ) * field S a z) = kernel S a n z := by
  simp only [field, Finset.mul_sum, Real.exp_sum, Real.exp_natCast_mul,
    Real.exp_log (factor_pos _), kernel]

variable [Fintype I]

theorem kernel_integral_pos (n : ℕ) : 0 < ∫ z, kernel S a n z ∂XY.product I := by
  simp_rw [← exp_field]
  exact integral_exp_pos (((continuous_field S a).const_mul _).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _))

variable [DecidableEq I] {W : (I → Circle) → ℝ}

theorem tendsto_kernel (hW : Continuous W) :
    Tendsto (fun n : ℕ => (∫ z, kernel S a n z * W z ∂XY.product I) /
      (∫ z, kernel S a n z ∂XY.product I)) atTop (𝓝 (pinned S W a)) := by
  have hm (z : I → Circle) (i : I) (_ : i ∈ S) :
      Real.log (2 + XY.re (z i / a i)) ≤ Real.log (2 + XY.re (a i / a i)) :=
    factor_max _ _
  have he (z : I → Circle) (hz : field S a z = field S a a) : pinned S W z = pinned S W a :=
    pinned_congr S W fun i hi => eq_of_factor_max ((Finset.sum_eq_sum_iff_of_le (hm z)).mp hz i hi)
  have ht := FixedCenter.tendsto_tilted_of_max (XY.product I) (continuous_field S a)
    (continuous_pinned S hW) (fun z => Finset.sum_le_sum (hm z)) he
  refine (ht.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n => ?_)
  have hd (z w : I → Circle) (h : ∀ i ∈ S, z i = w i) : kernel S a n z = kernel S a n w :=
    Finset.prod_congr rfl fun i hi => by rw [h i hi]
  simp only [Function.comp_apply, integral_tilted, exp_field, smul_eq_mul, div_mul_eq_mul_div,
    integral_div, integral_pinned S hW (continuous_kernel S a n) hd]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
