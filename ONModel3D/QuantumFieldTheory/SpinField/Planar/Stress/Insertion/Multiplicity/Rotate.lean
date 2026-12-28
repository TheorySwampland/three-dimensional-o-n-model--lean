module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Model

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Spin-two covariance integrated along the coordinate rotations.
The two skew terms in the derivative cancel, once for each tensor
index. -/

open Stress.Visible.Spin
open Real Matrix

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    {T : Family (Primary G Δ 3)} {i j : Fin 3} {n : ℕ} {z : Config 2 n}

def rotor (i j : Fin 3) (v : Point 2) (k : Fin 3) : ℝ :=
  (if k = i then v j else 0) - (if k = j then v i else 0)

theorem rotor_skew (i j : Fin 3) (u v : Point 2) :
    ∑ k, (rotor i j u k * v k + u k * rotor i j v k) = 0 := by
  simp [rotor,sub_mul,mul_sub,ite_mul,mul_ite,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem double_skew (i j : Fin 3) (U V : Family ℝ) :
    (∑ k, ∑ l, (action U i j k l * V k l + U k l * action V i j k l)) = 0 := by
  have he (k l : Fin 3) :
      action U i j k l * V k l + U k l * action V i j k l =
      (rotor i j (fun a => U a l) k * V k l + U k l * rotor i j (fun a => V a l) k) +
      (rotor i j (U k) l * V k l + U k l * rotor i j (V k) l) := by
    unfold rotor action
    ring
  have hr (k) : (∑ l, (action U i j k l * V k l + U k l * action V i j k l)) =
      ∑ l, (rotor i j (fun a => U a l) k * V k l + U k l * rotor i j (fun a => V a l) k) := by
    simp_rw [he]
    rw [Finset.sum_add_distrib,rotor_skew i j (U k) (V k),add_zero]
  simp_rw [hr]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => rotor_skew i j (fun a => U a l) (fun a => V a l)

theorem plane_velocity (hij : i < j) (v : Point 2) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun r => plane i j r v k) (rotor i j (plane i j t v) k) t := by
  have hd := (plane_deriv i j (plane i j t v)).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (by simp)
  rw [one_smul] at hd
  have hv := hasDerivAt_pi.mp hd k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,axis,Pi.single_apply,
    mul_ite,mul_one,mul_zero] at hv
  refine hv.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,← plane_add hij.ne,sub_add_cancel]

def conjugated (i j : Fin 3) (A : Tensor) (t : ℝ) :=
  planeFrame i j t * A * (planeFrame i j t).transpose


theorem conjugated_entry (i j : Fin 3) (A : Tensor) (t : ℝ) (a b : Fin 3) :
    conjugated i j A t a b =
      ∑ k, plane i j t (A.col k) a * plane i j t (axis k) b := by
  rw [conjugated,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← plane_mulVec,← plane_mulVec,axis,mulVec_single_one]
  rfl

theorem conjugated_derivative (hij : i < j) (A : Tensor) (t : ℝ) (a b : Fin 3) :
    HasDerivAt (fun s => conjugated i j A s a b)
      (action (fun k l => conjugated i j A t k l) i j a b) t := by
  have hd (k : Fin 3) := (plane_velocity hij (A.col k) a t).fun_mul
    (plane_velocity hij (axis k) b t)
  have he :
      (∑ k, (rotor i j (plane i j t (A.col k)) a * plane i j t (axis k) b +
        plane i j t (A.col k) a * rotor i j (plane i j t (axis k)) b)) =
      action (fun k l => conjugated i j A t k l) i j a b := by
    simp only [rotor,action,conjugated_entry,sub_mul,mul_sub,ite_mul,mul_ite,
      zero_mul,mul_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [← he]
  simp_rw [conjugated_entry]
  exact HasDerivAt.fun_sum fun k _ => hd k

def testMatrix (T : Family (Primary G Δ 3)) (l : Fin n → Fin 2) (z : Config 2 n) :
    Family ℝ := fun a b => ⟪(T a b).val,state G Δ l z⟫_ℝ

theorem test_derivative (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hij : i < j) (l : Fin n → Fin 2)
    (hz : Good z) (a b : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => testMatrix T l (plane i j s ∘ z) a b)
      (action (testMatrix T l (plane i j t ∘ z)) i j a b) t := by
  have ht := hz.plane hij.ne t
  have hd := (turn_deriv_state hc hij.ne l ht).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (by simp)
  rw [one_smul] at hd
  have he := (hasDerivAt_const t (T a b).val).inner ℝ hd
  rw [inner_zero_left,add_zero,← J_state hc hb hij.ne _ _ ht,
    covariant_J hc hb hT hij,values_action] at he
  have hv : ⟪WardFlux.Single.action (values T) a b i j,
      state G Δ l (plane i j t ∘ z)⟫_ℝ =
      action (testMatrix T l (plane i j t ∘ z)) i j a b := by
    simp only [action,WardFlux.Single.action,values,testMatrix,inner_add_left,inner_sub_left]
    split_ifs <;> simp
  rw [hv] at he
  refine he.congr_of_eventuallyEq (.of_forall fun s => ?_)
  dsimp only [testMatrix,Function.comp_apply]
  rw [turn_state hc hij.ne _ _ ht]
  have hp : plane i j (s-t) ∘ plane i j t ∘ z = plane i j s ∘ z := by
    funext k
    simp only [Function.comp_apply,← plane_add hij.ne,sub_add_cancel]
  rw [hp]

def Carries (T : Family (Primary G Δ 3)) (Q : Tensor) : Prop :=
  ∀ {n} (l : Fin n → Fin 2) (z : Config 2 n), Good z → ∀ A : Tensor,
    ⟪polarize (values T) (Q * A * Q.transpose),state G Δ l (Q.mulVec ∘ z)⟫_ℝ =
    ⟪polarize (values T) A,state G Δ l z⟫_ℝ

theorem carries_plane (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hij : i < j) (t : ℝ) :
    Carries T (planeFrame i j t) := by
  intro n l z hz A
  let f := fun s => ∑ a, ∑ b, conjugated i j A s a b * testMatrix T l (plane i j s ∘ z) a b
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    rw [← double_skew i j (fun a b => conjugated i j A s a b)
      (testMatrix T l (plane i j s ∘ z))]
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (conjugated_derivative hij A s a b).fun_mul (test_derivative hc hb hT hij l hz a b s)
  have he := is_const_of_deriv_eq_zero (f := f)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hp : plane i j 0 ∘ z = z := funext fun k => plane_zero _ _ _
  have hq : conjugated i j A 0 = A := by
    simp [conjugated,planeFrame]
  have he' : (planeFrame i j t).mulVec = plane i j t := funext (plane_mulVec i j t)
  simp only [f,hp,hq,testMatrix] at he
  simp only [polarize,sum_inner,real_inner_smul_left,values,he']
  exact he

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
