module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Forms

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Rotations on the full sphere Hilbert space and their derivatives
on point configurations. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

variable {i j : Fin 3} {n : ℕ} {x : Config 2 n}

theorem clm_ext_vector {u v : Space G Δ →L[ℝ] Space G Δ}
    (h : ∀ a : Word, u (vector G Δ a) = v (vector G Δ a)) : u = v := by
  apply ContinuousLinearMap.ext
  intro z
  refine (dense_lift G Δ).induction_on (p := fun y => u y = v y) z
    (isClosed_eq u.continuous v.continuous) fun p => ?_
  rw [← lin_vector, lin_combine]
  simp only [combine,map_sum,map_smul,h]

theorem flow_state (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (l : Fin n → Fin 2) (hx : Good x) :
    flow G Δ t (state G Δ l x) = energy Δ n t • state G Δ l (t • x) := by
  rw [state,dite_eq_left hx]
  exact flow_vector hc hb ht (hx.word l)

theorem Good.plane (hx : Good x) (h : i ≠ j) (θ : ℝ) :
    Good (Radial.plane i j θ ∘ x) := by
  have he : (planeFrame i j θ).mulVec = Radial.plane i j θ := funext (plane_mulVec i j θ)
  rw [← he]
  exact hx.spatial (plane_orthogonal h θ)

def turn (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (i j : Fin 3) (θ : ℝ) :
    Space G Δ →L[ℝ] Space G Δ := spatial G Δ (planeFrame i j θ)

theorem turn_state (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (θ : ℝ) (l : Fin n → Fin 2) (hx : Good x) :
    turn G Δ i j θ (state G Δ l x) = state G Δ l (plane i j θ ∘ x) := by
  rw [turn,spatial_state hc (plane_orthogonal h θ) l hx,
    show (planeFrame i j θ).mulVec = plane i j θ from funext (plane_mulVec i j θ)]

theorem turn_inner (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (θ : ℝ) (u v : Space G Δ) :
    ⟪turn G Δ i j θ u,turn G Δ i j θ v⟫_ℝ = ⟪u,v⟫_ℝ :=
  spatial_inner hc (plane_orthogonal h θ) u v

theorem turn_zero (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (v : Space G Δ) :
    turn G Δ i j 0 v = v := by
  have he : turn G Δ i j 0 = ContinuousLinearMap.id ℝ (Space G Δ) := by
    apply clm_ext_vector
    intro a
    rw [vector_eq_state,turn_state hc h _ _ a.good,ContinuousLinearMap.id_apply]
    simp only [Function.comp_def,plane_zero]
  rw [he,ContinuousLinearMap.id_apply]

theorem turn_add (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (α β : ℝ)
    (v : Space G Δ) :
    turn G Δ i j (α+β) v = turn G Δ i j α (turn G Δ i j β v) := by
  have he : turn G Δ i j (α+β) = (turn G Δ i j α).comp (turn G Δ i j β) := by
    apply clm_ext_vector
    intro a
    rw [vector_eq_state,ContinuousLinearMap.comp_apply,turn_state hc h _ _ a.good,
      turn_state hc h _ _ a.good,turn_state hc h _ _ (a.good.plane h β)]
    simp only [Function.comp_def,plane_add h]
  exact DFunLike.congr_fun he v

theorem turn_adjoint (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (θ : ℝ) (u v : Space G Δ) :
    ⟪turn G Δ i j θ u,v⟫_ℝ = ⟪u,turn G Δ i j (-θ) v⟫_ℝ := by
  have he := turn_inner hc h (-θ) (turn G Δ i j θ u) v
  rw [← turn_add hc h,neg_add_cancel,turn_zero hc h] at he
  exact he.symm

theorem turn_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (h : i ≠ j) (θ : ℝ) (v : Space G Δ) :
    turn G Δ i j θ (flow G Δ t v) = flow G Δ t (turn G Δ i j θ v) := by
  have he : (turn G Δ i j θ).comp (flow G Δ t) = (flow G Δ t).comp (turn G Δ i j θ) := by
    apply clm_ext_vector
    intro a

    rw [vector_eq_state,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      flow_state hc hb ht _ a.good, map_smul,turn_state hc h _ _ (a.good.shrink ht.1 ht.2),
      turn_state hc h _ _ a.good,flow_state hc hb ht _ (a.good.plane h θ)]
    have hv : plane i j θ ∘ (t • a.point) = t • (plane i j θ ∘ a.point) := by
      funext k
      simp only [Function.comp_apply,Pi.smul_apply,← plane_mulVec,Matrix.mulVec_smul]
    rw [hv]
  exact DFunLike.congr_fun he v

theorem turn_deriv_state (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j)
    (l : Fin n → Fin 2) (hx : Good x) :
    HasDerivAt (fun θ => turn G Δ i j θ (state G Δ l x)) (M G Δ l x i j) 0 := by
  have he : plane i j 0 ∘ x = x := by funext k; simp
  have hd : HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) x) (plane i j 0 ∘ x) := by
    rw [he]
    exact state_deriv hc l hx
  have hd' := hd.comp_hasDerivAt 0 (rotation_deriv i j x)
  exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun θ => turn_state hc h θ l hx)

theorem turn_deriv_lift (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (p : Raw) :
    HasDerivAt (fun θ => turn G Δ i j θ (lift G Δ p)) (M₀ G Δ i j p) 0 := by
  have he (a : Word) :
      HasDerivAt (fun θ => turn G Δ i j θ (vector G Δ a)) (Word.M G Δ i j a) 0 := by
    rw [vector_eq_state]
    exact turn_deriv_state hc h a.label a.good
  simp only [← lin_vector, M₀,lin_combine, combine,map_sum,map_smul]
  exact HasDerivAt.fun_sum fun k _ => (he k.val).fun_const_smul (p k.val)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
