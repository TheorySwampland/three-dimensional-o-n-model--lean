module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Primary

/-! Internal sign cancellation and spatial inversion parity survive
the same orthogonal energy cutoff. No basis of parity eigenvectors is
required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open QFTInfra.CFT Stress Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Internal SpatialEven)
open Thermal.Infrared.Energy (cut cut_invariant cut_frame spatial_adjoint)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {x : Space G Δ}

private def neutral (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) :
    Submodule ℝ (Space G Δ) where
  carrier := {z | Internal z}
  zero_mem' := fun _ _ => inner_zero_left _
  add_mem' := by
    intro x y hx hy a ha
    rw [inner_add_left,hx a ha,hy a ha,add_zero]
  smul_mem' := by
    intro c x hx a ha
    rw [real_inner_smul_left,hx a ha,mul_zero]

private theorem closed (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) :
    IsClosed (neutral G Δ : Set (Space G Δ)) := by
  change IsClosed {z : Space G Δ | ∀ a : Word, ¬Mirror.Balanced a.label →
    ⟪z,vector G Δ a⟫_ℝ = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc hb in
theorem cut_internal (p : ℝ) (hx : Internal x) : Internal (cut hc hb p x) := by
  refine cut_invariant hc hb p (closed G Δ) ?_ hx
  intro t ht y hy w hw
  rw [flow_symm hc hb ht,vector_eq_state,flow_state hc hb ht _ w.good,real_inner_smul_right,
    Internal.state hy hw (w.good.shrink ht.1 ht.2),mul_zero]

private theorem negative (x : Space G Δ) (hx : spatial G Δ (-1) x = x)
    (h : (-(1:Tensor)).transpose * (-1) = 1) (hc : G.IsConformal (fun _ => Δ)) :
    SpatialEven x := by
  intro a
  have he : (-1:Tensor).mulVec ∘ a.point = -a.point := by
    funext i
    rw [Function.comp_apply,Matrix.neg_mulVec,Matrix.one_mulVec,Pi.neg_apply]
  have ht := spatial_adjoint hc h x (vector G Δ a)
  rw [hx,Matrix.transpose_neg,Matrix.transpose_one,vector_eq_state,
    spatial_state hc h _ a.good,he] at ht
  rw [vector_eq_state,vector_eq_state]
  exact ht.symm

theorem cut_even (p : ℝ) (hx : spatial G Δ (-1) x = x) :
    SpatialEven (cut hc hb p x) := by
  have ht : (-(1:Tensor)).transpose * (-1) = 1 := by simp
  exact negative _ (by rw [← cut_frame hc hb _ ht,hx]) ht hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
end
