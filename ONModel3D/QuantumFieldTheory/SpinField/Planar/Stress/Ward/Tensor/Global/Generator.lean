module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Eigen

/-! # Finite changes of chart for the four families of generators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open ScalarStressKernel (dimension transform)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {V U : Point 2 → Point 2}

namespace Curve

open Motion

private theorem skew (V : Point 2 → Point 2) (u : Point 2) (R : Tensor)
    (r : ℝ) (hR : R.transpose = -R)
    (hj : ∀ a b, jac V u a b = R a b + if a = b then r else 0) :
    rotation V u = R ∧ (∑ b, jac V u b b) = 3*r := by
  have hr (a b : Fin 3) : R b a = -R a b :=
    congrArg (fun Q : Tensor => Q a b) hR
  have hd (b : Fin 3) : R b b = 0 := by linarith only [hr b b]
  constructor
  · ext a b
    rw [rotation, Matrix.of_apply, hj, hj, hr a b]
    simp only [eq_comm (a := b) (b := a)]
    ring
  simp [hj,hd]

def translation (c : Point 2) : Curve (fun _ => c) where
  point t u := u + t • c
  scale _ _ := 1
  frame _ _ := 1
  point_zero u := by simp
  frame_zero _ := rfl
  scale_zero _ := rfl
  velocity u := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const c).const_add u
  spin u A a b := by
    have hh : rotation (fun _ => c) u = 0 := by ext; simp [rotation,jac]
    simp only [bracket,hh,zero_mul,mul_zero,sub_zero,Matrix.zero_apply]
    exact hasDerivAt_const _ _
  rate u := by
    simp only [jac,fderiv_const_apply,zero_apply,Finset.sum_const_zero,
      neg_zero,zero_div]
    exact hasDerivAt_const _ _
  covariance := by
    intro G Δ hg n l x hx
    refine Eventually.of_forall fun t => ?_
    simpa only [Function.comp_def,Matrix.one_mulVec,one_smul,Real.one_rpow,Finset.prod_const_one] using
      (hg.primary n l x hx).1 1 (t • c) 1 (by simp) one_pos

def dilation : Curve id where
  point t u := (1+t) • u
  scale t _ := (1+t)⁻¹
  frame _ _ := 1
  point_zero u := by simp
  frame_zero _ := rfl
  scale_zero _ := by simp
  velocity u := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).smul_const u
  spin u A a b := by
    have hh : rotation id u = 0 := by
      ext i j
      simp [rotation,jac_id,eq_comm (a := j) (b := i)]
    simp only [bracket,hh,zero_mul,mul_zero,sub_zero,Matrix.zero_apply]
    exact hasDerivAt_const _ _
  rate u := by
    refine (((hasDerivAt_id' (0:ℝ)).const_add 1).inv (by norm_num)).congr_deriv ?_
    norm_num [jac_id]
  covariance := by
    intro G Δ hg n l x hx
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    have hr : 0 < 1+t := by linarith
    simpa only [Function.comp_def,Matrix.one_mulVec,add_zero,Real.rpow_neg hr.le,
      Real.rpow_sum_of_pos hr,Real.inv_rpow hr.le,Finset.prod_inv_distrib] using
      (hg.primary n l x hx).1 1 0 (1+t) (by simp) hr

def rotate (j k : Fin 3) : Curve (rotateField j k) where
  point t u := (turn j k t).transpose.mulVec u
  scale _ _ := 1
  frame t _ := (turn j k t).transpose
  point_zero u := by simp
  frame_zero _ := by simp
  scale_zero _ := rfl
  velocity u := inverse_turn_deriv_point j k u
  spin u A a b := by
    have hh := (skew (rotateField j k) u (-Motion.J j k) 0
      (by simp [J_transpose]) (by simp [jac_rotate])).1
    rw [bracket,hh,neg_mul,mul_neg,neg_sub_neg]
    simp only [Matrix.transpose_transpose]
    let E : Tensor →ₗ[ℝ] ℝ :=
      { toFun := fun M => M a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    open scoped Matrix.Norms.Operator in
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (turn_deriv_polarization j k A)
  rate u := by
    have hh := (skew (rotateField j k) u (-Motion.J j k) 0
      (by simp [J_transpose]) (by simp [jac_rotate])).2
    rw [hh,mul_zero,neg_zero,zero_div]
    exact hasDerivAt_const _ _
  covariance := by
    intro G Δ hg n l x hx
    refine Eventually.of_forall fun t => ?_
    have hQ := mul_eq_one_comm.mp (turn_orthogonal j k t)
    simpa only [Function.comp_def,one_smul,add_zero,Real.one_rpow,Finset.prod_const_one] using
      (hg.primary n l x hx).1 (turn j k t).transpose 0 1
        (by rw [Matrix.transpose_transpose]; exact hQ) one_pos

def special (j : Fin 3) : Curve (fun u => specialField u j) where
  point := Chart.move j
  scale := Chart.den j
  frame := Chart.rotor j
  point_zero := Chart.move_zero j
  frame_zero := Chart.rotor_zero j
  scale_zero := Chart.den_zero j
  velocity := Chart.move_deriv j
  spin u A a b := by
    have hh := (skew (fun z => specialField z j) u (specialFrame u j) (2*u j)
      (Chart.specialFrame_skew j u) (jac_special j u)).1
    rw [bracket, hh]
    exact Chart.rotated_deriv j u A a b
  rate u := by
    have hh := (skew (fun z => specialField z j) u (specialFrame u j) (2*u j)
      (Chart.specialFrame_skew j u) (jac_special j u)).2
    refine (Chart.den_deriv j u).congr_deriv ?_
    rw [hh]
    ring
  covariance := by
    intro G Δ hg n l x hx
    have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < Chart.den j t (x i) :=
      eventually_all.mpr fun i => Chart.den_eventually j (x i)
    exact hs.mono fun _ ht => Chart.primary hg l hx ht

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global
end
