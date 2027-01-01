module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In exterior coordinates an ordinary translation contributes a
special vector field and the logarithmic derivative of the weights. -/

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

private theorem ray_radius {p : Point 2} (hp : p ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => radius (p + t • axis i)) (p i / radius p) 0 := by
  rw [← radius_partial hp i]
  exact through ((radius_smooth hp).differentiableAt (by simp)) (axis i)

theorem image_step (hx : Good x) (i : Fin 3) :
    HasDerivAt (fun t => image (step x i t)) (-special (image x) i) 0 := by
  refine hasDerivAt_pi.mpr fun k => ?_
  have hp := hx.2.1 k
  have hr := (radius_pos hp).ne'
  have h : radius (x k + (0:ℝ) • axis i) ≠ 0 := by simpa only [zero_smul,add_zero] using hr
  have hd := (((ray_radius hp i).pow 2).inv (pow_ne_zero 2 h)).smul
    (ray_deriv (x k) (axis i))
  simp only [Pi.inv_apply,Pi.pow_apply,zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hd
  convert hd using 1
  · rfl
  ext a
  simp only [Pi.neg_apply,special,image,Function.comp_apply,inv_radius hp]
  simp only [Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,inversion,smul_eq_mul]
  field_simp
  ring

private theorem factor_step (Δ : ℝ) {p : Point 2} (hp : p ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => radius (p + t • axis i)^(2*Δ) / radius p^(2*Δ))
      (2*Δ*inversion p i) 0 := by
  have hr := radius_pos hp
  have h : radius (p + (0:ℝ) • axis i) ≠ 0 := by simpa only [zero_smul,add_zero] using hr.ne'
  have hd := ((ray_radius hp i).rpow_const (p := 2*Δ) (Or.inl h)).div_const
    (radius p^(2*Δ))
  rw [Real.rpow_sub_one h,zero_smul,add_zero] at hd
  have hn := (Real.rpow_pos_of_pos hr (2*Δ)).ne'
  convert hd using 1
  change 2*Δ*((radius p^2)⁻¹ * p i) = _
  field_simp

theorem size_step (Δ : ℝ) (hx : Good x) (i : Fin 3) :
    HasDerivAt (fun t => Stress.Insertion.Radial.size Δ (step x i t))
      (Stress.Insertion.Radial.size Δ x * specialCoefficient Δ (image x) i) 0 := by
  have hd := HasDerivAt.finsetProd (u := Finset.univ)
    (fun k _ => factor_step Δ (hx.2.1 k) i)
  have hz (k : Fin n) : radius (x k) ^ (2*Δ) ≠ 0 :=
    (Real.rpow_pos_of_pos (radius_pos (hx.2.1 k)) _).ne'
  have hi : HasDerivAt (fun t => Stress.Insertion.Radial.size Δ (step x i t) /
      Stress.Insertion.Radial.size Δ x) (specialCoefficient Δ (image x) i) 0 := by
    simp only [Stress.Insertion.Radial.size,step,translation,Pi.add_apply,Pi.smul_apply,
      ← Finset.prod_div_distrib,specialCoefficient,image,Function.comp_apply]
    simpa only [Finset.prod_fn,zero_smul,add_zero,div_self (hz _),Finset.prod_const_one,
      one_smul,← Finset.mul_sum] using hd
  exact (hi.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (mul_div_cancel₀ _ (size_pos Δ hx).ne').symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
