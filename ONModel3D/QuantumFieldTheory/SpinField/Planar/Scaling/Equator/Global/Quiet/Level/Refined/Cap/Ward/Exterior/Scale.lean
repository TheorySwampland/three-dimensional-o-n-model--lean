module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Definition
import Mathlib.Tactic.Ring

/-! Dilation of an exterior configuration accounts for both the
radial energy and the dimensions of the magnetic insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis inversion ScalarStressKernel)
open Stress.Insertion.Radial
open Stress.Geometry (radius_pos)
open Filter
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {n : ℕ}
    {w x : Config 2 n} {v : Space G Δ}

private theorem scale_value (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ d v) (l : Fin n → Fin 2) (hw : Good (image w))
    {t : ℝ} (ht : UnitRadius t) :
    value v l (t⁻¹ • w) = Stress.Insertion.Radial.energy Δ n t * t^d * value v l w := by
  have h : image (t⁻¹ • w) = t • image w := by
    funext i
    simp only [image,Function.comp_apply,Pi.smul_apply,inv_scale (inv_pos.mpr ht.1),inv_inv]
  have he := flow_symm hc hb ht v (state G Δ l (image w))
  rw [hv t ht,flow_state hc hb ht _ hw,real_inner_smul_left,real_inner_smul_right] at he
  rw [value,value,h,size_scale Δ ht.1]
  calc
    _ = Stress.Insertion.Radial.energy Δ n t * Stress.Insertion.Radial.size Δ (image w) *
        (Stress.Insertion.Radial.energy Δ n t * ⟪v,state G Δ l (t • image w)⟫) := by ring
    _ = _ := by rw [← he]; ring

theorem derivative_scale (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hv : Eigen G Δ d v) (l : Fin n → Fin 2) (hw : Good (image w)) :
    fderiv ℝ (value v l) w w = -((n:ℝ)*Δ + d) * value v l w := by
  have h : HasDerivAt (fun t : ℝ => t⁻¹ • w) (-w) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).inv one_ne_zero).smul_const w
  have h₁ : HasDerivAt (fun t : ℝ => value v l (t⁻¹ • w))
      (-fderiv ℝ (value v l) w w) 1 := by
    have hd : HasFDerivAt (value v l) (fderiv ℝ (value v l) w) ((1:ℝ)⁻¹ • w) := by
      rw [inv_one,one_smul]
      exact (differentiable hc v l hw).hasFDerivAt
    rw [← map_neg]
    exact hd.comp_hasDerivAt 1 h
  have h₂ : HasDerivAt (fun t : ℝ => Stress.Insertion.Radial.energy Δ n t * t^d * value v l w)
      (((n:ℝ)*Δ + d) * value v l w) 1 := by
    simpa using ((energy_deriv Δ n).mul
      ((hasDerivAt_id' (1:ℝ)).rpow_const (p := d) (Or.inl one_ne_zero))).mul_const (value v l w)
  rw [neg_mul,← neg_eq_iff_eq_neg]
  refine tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.mp h₁).1
    ((hasDerivAt_iff_tendsto_slope_left_right.mp h₂).1.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [slope_def_field,slope_def_field,scale_value hc hb hv l hw ⟨ht.1,ht.2.le⟩,
    scale_value hc hb hv l hw unit_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
