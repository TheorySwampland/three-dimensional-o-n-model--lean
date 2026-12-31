module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second spatial moment of the homogeneous two-point function is
the squared norm of the strong translation derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Set
open UniqueCFT.Geometry.Wedge (Translation Point)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : Translation H} {v : Point} {x y : H}

attribute [local instance] InnerProductSpace.complexToReal

theorem second (hh : ∀ t : ℝ, (⟪x,T.op (t • v) x⟫_ℂ).re = ‖x‖^2/(1+t^2)^3)
    (hd : HasDerivAt (fun t : ℝ => T.op (t • v) x) y 0) :
    ‖y‖^2 = 6*‖x‖^2 := by
  have ht : Tendsto (fun t : ℝ => ‖t⁻¹ • (T.op (t • v) x - x)‖^2)
      (𝓝[>] 0) (𝓝 (‖y‖^2)) := by
    simpa only [zero_add,zero_smul,T.zero,one_apply_eq_self] using
      hd.tendsto_slope_zero_right.norm.pow 2
  let f (t : ℝ) := 2*‖x‖^2*(3+3*t^2+t^4)/(1+t^2)^3
  have hc : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
  have he : f 0 = 6*‖x‖^2 := by unfold f; ring
  refine tendsto_nhds_unique ht (((hc.tendsto' 0 _ he).mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < t := ht'
  have hn := (T.iso (t • v)).norm_map_of_map_zero (map_zero _) x
  unfold f
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,norm_sub_sq_real,hn,
    real_inner_comm,real_inner_eq_re_inner ℂ,RCLike.re_to_complex,hh]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
