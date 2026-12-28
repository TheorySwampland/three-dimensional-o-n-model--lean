module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Expansion

/-! Projections onto the closed backward bands commute with orthogonal
changes of frame. They preserve every closed, heat-invariant sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}

theorem band_map (T : Space G Δ →L[ℝ] Space G Δ)
    (ht : ∀ r, UnitRadius r → ∀ z, flow G Δ r (T z) = T (flow G Δ r z))
    (hx : x ∈ Band G Δ p) : T x ∈ Band G Δ p := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨C,hC⟩ := hu.bound
  refine ⟨fun r => T (u r),⟨?_,‖T‖ * C,?_⟩,rfl⟩
  · intro r s hr hs
    rw [ht _ hr,hu.agrees r s hr hs]
  intro r hr
  rw [mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC r hr) (norm_nonneg _))

theorem commute_projection [W.HasOrthogonalProjection]
    (T U : Space G Δ →L[ℝ] Space G Δ) (h : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,U y⟫_ℝ)
    (hT : ∀ z ∈ W, T z ∈ W) (hU : ∀ z ∈ W, U z ∈ W) (x : Space G Δ) :
    W.starProjection (T x) = T (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hT _ (W.starProjection_apply_mem x)) fun y hy => ?_
  rw [← map_sub,h]
  exact W.starProjection_inner_eq_zero _ _ (hU y hy)

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc hb in
theorem spatial_flow (hQ : Q.transpose * Q = 1) (ht : UnitRadius t) (x : Space G Δ) :
    flow G Δ t (Radial.spatial G Δ Q x) = Radial.spatial G Δ Q (flow G Δ t x) := by
  refine congrArg (fun A : Space G Δ →L[ℝ] Space G Δ => A x)
    (clm_ext_vector (u := (flow G Δ t).comp (Radial.spatial G Δ Q))
      (v := (Radial.spatial G Δ Q).comp (flow G Δ t)) fun w => ?_)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,vector_eq_state,
    spatial_state hc hQ _ w.good,flow_state hc hb ht _ (w.good.spatial hQ),
    flow_state hc hb ht _ w.good,map_smul,spatial_state hc hQ _ (w.good.shrink ht.1 ht.2)]
  congr 2
  funext k
  exact (Matrix.mulVec_smul Q t (w.point k)).symm

include hc in
theorem spatial_adjoint (hQ : Q.transpose * Q = 1) (x y : Space G Δ) :
    ⟪Radial.spatial G Δ Q x,y⟫_ℝ = ⟪x,Radial.spatial G Δ Q.transpose y⟫_ℝ := by
  have ht : Q.transpose.transpose * Q.transpose = 1 := by
    rw [transpose_transpose,mul_eq_one_comm.mp hQ]
  have hh : (Radial.spatial G Δ Q).comp (Radial.spatial G Δ Q.transpose) =
      ContinuousLinearMap.id ℝ (Space G Δ) := by
    apply clm_ext_vector
    intro w
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,vector_eq_state,
      spatial_state hc ht _ w.good,spatial_state hc hQ _ (w.good.spatial ht)]
    congr 1
    funext k
    rw [Function.comp_apply,Function.comp_apply,mulVec_mulVec,mul_eq_one_comm.mp hQ,one_mulVec]
  have he := spatial_inner hc hQ x (Radial.spatial G Δ Q.transpose y)
  rw [← ContinuousLinearMap.comp_apply,hh,ContinuousLinearMap.id_apply] at he
  exact he

def cut (p : ℝ) : Space G Δ →L[ℝ] Space G Δ :=
  let _ : CompleteSpace ↥(Band G Δ p) := (Spin.closed_band hc hb p).completeSpace_coe
  (Band G Δ p).starProjection

theorem cut_mem (p : ℝ) (x : Space G Δ) : cut hc hb p x ∈ Band G Δ p := by
  let _ : CompleteSpace ↥(Band G Δ p) := (Spin.closed_band hc hb p).completeSpace_coe
  unfold cut
  exact Submodule.starProjection_apply_mem _ _

theorem cut_perp (p : ℝ) (x : Space G Δ) : x - cut hc hb p x ∈ (Band G Δ p)ᗮ := by
  let _ : CompleteSpace ↥(Band G Δ p) := (Spin.closed_band hc hb p).completeSpace_coe
  unfold cut
  exact (Band G Δ p).sub_starProjection_mem_orthogonal x

theorem cut_norm (p : ℝ) (x : Space G Δ) : ‖cut hc hb p x‖ ≤ ‖x‖ := by
  let _ : CompleteSpace ↥(Band G Δ p) := (Spin.closed_band hc hb p).completeSpace_coe
  unfold cut
  exact Submodule.norm_starProjection_apply_le _ _

theorem cut_frame (p : ℝ) (hQ : Q.transpose * Q = 1) (x : Space G Δ) :
    cut hc hb p (Radial.spatial G Δ Q x) = Radial.spatial G Δ Q (cut hc hb p x) := by
  have ht : Q.transpose.transpose * Q.transpose = 1 := by
    rw [transpose_transpose,mul_eq_one_comm.mp hQ]
  let _ : CompleteSpace ↥(Band G Δ p) := (Spin.closed_band hc hb p).completeSpace_coe
  unfold cut
  exact commute_projection _ _ (spatial_adjoint hc hQ)
    (fun _ h => band_map _ (fun _ => spatial_flow hc hb hQ) h)
    (fun _ h => band_map _ (fun _ => spatial_flow hc hb ht) h) x

theorem cut_invariant (p : ℝ) (hw : IsClosed (W : Set (Space G Δ)))
    (hW : ∀ r, UnitRadius r → ∀ z ∈ W, flow G Δ r z ∈ W)
    (hx : x ∈ W) : cut hc hb p x ∈ W := by
  let _ : CompleteSpace ↥W := hw.completeSpace_coe
  have h (r : ℝ) (hr : UnitRadius r) (z : Space G Δ) :
      flow G Δ r (W.starProjection z) = W.starProjection (flow G Δ r z) :=
    (commute_projection _ _ (flow_symm hc hb hr) (hW r hr) (hW r hr) z).symm
  have he : cut hc hb p (W.starProjection x) = W.starProjection (cut hc hb p x) := by
    let _ : CompleteSpace ↥(Band G Δ p) := (Spin.closed_band hc hb p).completeSpace_coe
    unfold cut
    exact commute_projection _ _ W.inner_starProjection_left_eq_right
      (fun _ hz => band_map _ h hz) (fun _ hz => band_map _ h hz) x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at he
  exact Submodule.starProjection_eq_self_iff.mp he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
