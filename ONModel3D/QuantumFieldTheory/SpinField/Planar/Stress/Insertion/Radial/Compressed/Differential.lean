module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Adjoint

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

namespace Compressed

/-! Infinitesimal motion at the identity. The coordinate curves in the
radius and three translations agree with the previously constructed
dilation and special conformal generators. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s t : ℝ} {u v : Point 2}

theorem inverseShift_differentiable (w : Word) :
    DifferentiableAt ℝ (inverseShift w) 0 := by
  refine differentiableAt_pi.mpr fun i => ?_
  have h : w.outer i - 0 ≠ 0 := by simpa [Word.outer] using inv_ne (w.nonzero i)
  exact ((UniqueCFT.Kelvin.inv_smooth h).differentiableAt (by simp)).comp 0
    (differentiableAt_const (w.outer i) |>.sub differentiableAt_id)

theorem act_differentiable (hc : G.IsConformal (fun _ => Δ)) (w : Word) :
    DifferentiableAt ℝ (act G Δ w) (1,0) := by
  have hs : DifferentiableAt ℝ (fun a : ℝ × Point 2 => inverseShift w a.2) (1,0) :=
    (inverseShift_differentiable w).comp (f := fun a : ℝ × Point 2 => a.2) (1,0)
      differentiableAt_snd
  have hl : DifferentiableAt ℝ (fun a : ℝ × Point 2 => a.1 • inverseShift w a.2) (1,0) :=
    differentiableAt_fst.smul hs
  have hd : DifferentiableAt ℝ (state G Δ w.label)
      ((1:ℝ) • inverseShift w 0) := by
    rw [inverseShift_zero,one_smul]
    exact (state_deriv hc w.label w.good).differentiableAt
  have hp : DifferentiableAt ℝ (size Δ) (inverseShift w 0) := by
    rw [inverseShift_zero]
    exact (scale_smooth w.good Δ Finset.univ).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (fun a : ℝ × Point 2 => energy Δ w.length a.1) (1,0) :=
    (energy_deriv Δ w.length).differentiableAt.comp
      (f := fun a : ℝ × Point 2 => a.1) (1,0) differentiableAt_fst
  have hp' : DifferentiableAt ℝ (fun a : ℝ × Point 2 => size Δ (inverseShift w a.2)) (1,0) :=
    hp.comp (f := fun a : ℝ × Point 2 => inverseShift w a.2) (1,0) hs
  have hq : DifferentiableAt ℝ (fun a : ℝ × Point 2 =>
      size Δ (inverseShift w a.2) / w.scale Δ) (1,0) := by
    simp only [div_eq_mul_inv]
    exact hp'.mul (differentiableAt_const _)
  exact (he.mul hq).smul (hd.comp
    (f := fun a : ℝ × Point 2 => a.1 • inverseShift w a.2) (1,0) hl)

theorem act_axis (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (w : Word)
    (i : Fin 3) (t : ℝ) :
    act G Δ w (1,t • axis i) =
      multiplier Δ w.point i t • state G Δ w.label (twist w.point i t) := by
  rw [act,weight]
  dsimp only
  rw [energy_one,one_mul,one_smul]
  have he : size Δ (inverseShift w (t • axis i)) / w.scale Δ =
      multiplier Δ w.point i t := by
    rw [size,Word.scale,← Finset.prod_div_distrib,multiplier]
    refine Finset.prod_congr rfl fun k _ => ?_
    change radius (inversion (pole (w.point k) i t)) ^ (2*Δ) /
      radius (w.point k) ^ (2*Δ) = _
    rw [factor]
    by_cases h : pole (w.point k) i t = 0
    · rw [h]
      rw [Real.rpow_neg (show 0 ≤ radius (0:Point 2) from Real.sqrt_nonneg _)]
      by_cases ha : 2*Δ = 0
      · simp [ha]
      · simp [inversion,radius,Real.zero_rpow ha]
    rw [inv_radius h,Real.inv_rpow (radius_pos h).le,Real.rpow_neg (radius_pos h).le]
  rw [he]
  rfl

theorem act_radius_derivative (hc : G.IsConformal (fun _ => Δ)) (w : Word) :
    fderiv ℝ (act G Δ w) (1,0) (1,0) = Word.D G Δ w := by
  have hd : HasDerivAt (fun r : ℝ => (r,(0:Point 2))) (1,0) 1 :=
    (hasDerivAt_id' 1).prodMk (hasDerivAt_const 1 _)
  have he := (act_differentiable hc w).hasFDerivAt.comp_hasDerivAt 1 hd
  simp only [Function.comp_def,act_zero] at he
  exact he.unique (orbit_deriv hc w)

theorem act_axis_derivative (hc : G.IsConformal (fun _ => Δ)) (w : Word) (i : Fin 3) :
    fderiv ℝ (act G Δ w) (1,0) (0,axis i) = Word.K G Δ i w := by
  let f (r : ℝ) := ((1:ℝ),r • axis i)
  have hd : HasDerivAt f (0,axis i) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk
      ((hasDerivAt_id' 0).smul_const (axis i))
  have hp : DifferentiableAt ℝ (act G Δ w) (f 0) := by
    simpa [f] using act_differentiable hc w
  have he := hp.hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [Function.comp_def,f,act_axis,zero_smul] at he
  exact he.unique (twist_state hc w.label w.good i)

theorem act_derivative (hc : G.IsConformal (fun _ => Δ))
    (w : Word) (s : ℝ) (v : Point 2) :
    fderiv ℝ (act G Δ w) (1,0) (s,v) =
      s • Word.D G Δ w + ∑ i, v i • Word.K G Δ i w := by
  have he : (s,v) = s • ((1:ℝ),(0:Point 2)) + ∑ i, v i • ((0:ℝ),axis i) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext i
      simp [Prod.snd_sum,Finset.sum_apply,axis,Pi.single_apply]
  rw [he,map_add,map_smul,act_radius_derivative hc,map_sum]
  simp only [map_smul,act_axis_derivative hc]

end Compressed

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
