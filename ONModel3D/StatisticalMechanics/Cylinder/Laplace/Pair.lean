module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Definition
import Mathlib.Tactic

/-! Rotation invariance and exact integration of a pair of angular kernels.
The vector factorization also covers an antipodal pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open Direction MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

theorem angular_act (t : ℝ) (g : GroupO N) (e x : Spin N) :
    angular t (Frame.act g e) (Frame.act g x) = angular t e x := by
  rw [angular,angular,Frame.act_val,Frame.act_val,LinearIsometryEquiv.inner_map_map]

theorem integral_angular (t : ℝ) (e : Spin N) : (∫ x, angular t e x ∂sphereLaw N) = b N t := by
  rw [← (Frame.act_preserving (Frame.pick e)).integral_comp
    (Frame.act (Frame.pick e)).measurableEmbedding,b]
  refine integral_congr_ae <| ae_of_all _ fun x => ?_
  simpa only [Frame.act_north,Frame.pick_spec] using angular_act t (Frame.pick e) (north N) x

theorem factor (v : SpinSpace N) : ∃ e : Spin N, v = ‖v‖ • e.val := by
  by_cases h : v = 0
  · exact ⟨north N,by simp [h]⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr h
  let e : Spin N := ⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']⟩
  exact ⟨e,(smul_inv_smul₀ hn.ne' v).symm⟩

theorem integral_mul (t : ℝ) (e f : Spin N) :
    (∫ x, angular t e x * angular t f x ∂sphereLaw N) =
      Real.exp (t * (‖e.val + f.val‖ - 2)) * b N (t * ‖e.val + f.val‖) := by
  obtain ⟨u,hu⟩ := factor (e.val + f.val)
  rw [← integral_angular _ u,← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun x => ?_
  have he : ⟪e.val,x.val⟫_ℝ + ⟪f.val,x.val⟫_ℝ =
      ‖e.val + f.val‖ * ⟪u.val,x.val⟫_ℝ := by
    rw [← inner_add_left,← real_inner_smul_left,← hu]
  simp only [angular,← Real.exp_add]
  congr 1
  linear_combination t * he

theorem overlap_eq (t : ℝ) (e f : Spin N) :
    overlap t e f =
      Real.exp (t * (‖e.val + f.val‖ - 2)) * b N (t * ‖e.val + f.val‖) / b N (2*t) := by
  unfold overlap V
  simp only [div_mul_div_comm,Real.mul_self_sqrt (b_pos _ _).le]
  rw [integral_div,integral_mul]

theorem overlap_self (t : ℝ) (e : Spin N) : overlap t e e = 1 := by
  have he : ‖e.val + e.val‖ = 2 := by
    rw [← two_smul ℝ,norm_smul,norm_eq_of_mem_sphere]
    norm_num
  rw [overlap_eq,he,sub_self,mul_zero,Real.exp_zero,one_mul,mul_comm t,div_self (b_pos _ _).ne']

theorem integral_sq (t : ℝ) (e : Spin N) : (∫ x, V t e x ^ 2 ∂sphereLaw N) = 1 := by
  simp only [sq]
  exact overlap_self t e

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
