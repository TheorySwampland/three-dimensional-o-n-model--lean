module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Lower
import Mathlib.Tactic.Abel

/-! The mixed angular and translation derivatives agree by equality of the two Hessian entries. The free vector index supplies exactly the extra rotation term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


variable (d p : ℝ) (hd : d-1=p)

theorem mixed (h : i ≠ j) (k : Fin 3) (u : level G Δ d) (r : Fin n → Fin 2)
    (hz : Good z) :
    ⟪(lower hc hb d p hd k (generator hc hb d h u)).val,state G Δ r z⟫_ℝ =
      ⟪(generator hc hb p h (lower hc hb d p hd k u)).val,state G Δ r z⟫_ℝ +
        ⟪u.val,fderiv ℝ (state G Δ r) z (Stress.Insertion.Radial.angular (translation n k) i j)⟫_ℝ := by
  let a := translation n k
  let b := Stress.Insertion.Radial.angular z i j
  have h₁ := (hasDerivAt_const (0:ℝ) (generator hc hb d h u).val).inner ℝ
    (through (state_deriv hc r hz).differentiableAt a)
  have h₂ := (hasDerivAt_const (0:ℝ) u.val).inner ℝ (angular_deriv hc r hz a i j)
  rw [inner_zero_left,add_zero] at h₁ h₂
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    have ht : Tendsto (fun t : ℝ => z + t • a) (𝓝 0) (𝓝 z) := by
      simpa using (ray_deriv z a).continuousAt.tendsto
    filter_upwards [ht.eventually hz.eventually] with t ht
    exact test_state hc hb h u r ht))
  have h₃ := (hasDerivAt_const (0:ℝ) (lower hc hb d p hd k u).val).inner ℝ
    (through (state_deriv hc r hz).differentiableAt b)
  have h₄ := (hasDerivAt_const (0:ℝ) u.val).inner ℝ (P_deriv hc r hz b k)
  rw [inner_zero_left,add_zero] at h₃ h₄
  have hf := h₃.unique (h₄.congr_of_eventuallyEq (by
    have ht : Tendsto (fun t : ℝ => z + t • b) (𝓝 0) (𝓝 z) := by
      simpa using (ray_deriv z b).continuousAt.tendsto
    filter_upwards [ht.eventually hz.eventually] with t ht
    exact lower_state hc hb d p hd k u r ht))
  have hs := (state_smooth hc r hz).isSymmSndFDerivAt (by simp)
  rw [lower_state hc hb _ _ _ _ _ _ hz,test_state hc hb _ _ _ hz,P,M,he,hf,
    inner_add_right,hs a b]

theorem compatible (h : i ≠ j) (u : level G Δ d) :
    descend hc hb d p hd (generator hc hb d h u) =
      Triple.generator (generator hc hb p h) i j (descend hc hb d p hd u) := by
  apply PiLp.ext
  intro k
  rw [Triple.generator_apply,descend_apply,descend_apply,descend_apply,descend_apply]
  apply Subtype.ext
  apply inner_vector_ext
  intro w
  have he : Stress.Insertion.Radial.angular (translation w.length k) i j =
      (if k = j then translation w.length i else 0) -
        (if k = i then translation w.length j else 0) := by
    funext a
    simp [Stress.Insertion.Radial.angular,translation,axis,Pi.single_apply,ite_apply,eq_comm]
  rw [vector_eq_state,mixed hc hb d p hd h k u w.label w.good,he]
  split_ifs <;> simp only [map_sub,map_zero,inner_sub_right,inner_zero_right,Submodule.coe_sub,
    Submodule.coe_add,Submodule.coe_zero,inner_sub_left,inner_add_left,inner_zero_left,
    lower_state hc hb d p hd _ _ _ w.good,P] <;> abel

theorem casimir (u : level G Δ d) :
    descend hc hb d p hd ((action hc hb d).C u) =
      (Triple.action (action hc hb p)).C (descend hc hb d p hd u) := by
  rw [Angular.C,map_sub,map_sub,map_neg]
  simp only [action,compatible hc hb d p hd]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
