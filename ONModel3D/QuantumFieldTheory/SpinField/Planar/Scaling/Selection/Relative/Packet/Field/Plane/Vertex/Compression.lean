module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Compression.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The compressed map approaches the limiting reflection when the
pole recedes in a convergent direction. The denominator tends to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex.Compression

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Filter Matrix
open scoped Topology
open Stress.Geometry (radius_pos reflection_apply)

theorem limit {x : ℕ → Point 2} {u : Point 2}
    (hd : Tendsto (fun n => radius (x n)) atTop atTop)
    (hu : Tendsto (fun n => (radius (x n))⁻¹ • x n) atTop (𝓝 u))
    (hn : radius u = 1) (y : Point 2) :
    Tendsto (fun n => transform (x n) y) atTop (𝓝 ((Stress.reflection u).mulVec y)) ∧
      Tendsto (fun n => factor (x n) y) atTop (𝓝 1) := by
  let w := fun n => (radius (x n))⁻¹ • x n
  let t := fun n => (radius (x n))⁻¹
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hd
  have hw : Tendsto w atTop (𝓝 u) := hu
  have hy : ∀ᶠ n in atTop, x n ≠ 0 ∧ y ≠ x n := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_gt_atTop (radius y))] with i hi hy
    exact ⟨fun h => by simp [h,radius] at hi,fun h => hy.ne (congrArg radius h)⟩
  have hz : Tendsto (fun n => w n ⬝ᵥ y) atTop (𝓝 (u ⬝ᵥ y)) :=
    ((continuous_id.dotProduct (continuous_const (y := y))).tendsto u).comp hw
  have hf : Tendsto (fun n => factor (x n) y) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((ht.mul hz).const_mul 2)).add
      ((ht.pow 2).mul_const (radius y ^ 2))
    simp only [zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hy] with n h
    simp only [factor_eq h.1,w,t,smul_dotProduct,smul_eq_mul]
    ring
  have hr : Tendsto (fun n => (Stress.reflection (w n)).mulVec y)
      atTop (𝓝 ((Stress.reflection u).mulVec y)) := by
    simp_rw [reflection_apply]
    have ha := (Stress.Geometry.continuous_radius.tendsto u).comp hw
    exact tendsto_const_nhds.sub (((tendsto_const_nhds.div (ha.pow 2)
      (by rw [hn]; norm_num)).mul hz).smul hw)
  refine ⟨?_,hf⟩
  have hh := (hf.inv₀ one_ne_zero).smul (hr.add ((ht.const_mul (radius y ^ 2)).smul hw))
  rw [inv_one,mul_zero,zero_smul,add_zero,one_smul] at hh
  refine hh.congr' ?_
  filter_upwards [hy] with n h
  have hr' := (radius_pos h.1).ne'
  simp only [t,w,Stress.WardFlux.Chart.reflection_scale (inv_ne_zero hr'),form h.1 h.2,smul_smul]
  rw [mul_assoc,← sq,inv_pow,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex.Compression
end
