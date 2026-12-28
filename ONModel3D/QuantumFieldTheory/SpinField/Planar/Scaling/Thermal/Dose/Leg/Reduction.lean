module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Truncate

/-! Restrict the radial band test to any closed invariant subspace.
The projection of each global mode has the same energy, so no
separate choice of eigenbasis in the subspace is necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open QFTInfra.Foundation QFTInfra.CFT Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (modes Modes)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p d t : ℝ}
    {H : Submodule ℝ (Space G Δ)} {x y : Space G Δ}

structure Stable (H : Submodule ℝ (Space G Δ)) : Prop where
  closed : IsClosed (H : Set (Space G Δ))
  maps : ∀ t : ℝ, UnitRadius t → ∀ x ∈ H, flow G Δ t x ∈ H

variable (h : Stable H) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include h hc hb

theorem Stable.project [CompleteSpace H] (ht : UnitRadius t) (x : Space G Δ) :
    H.starProjection (flow G Δ t x) = flow G Δ t (H.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.maps t ht _ (H.starProjection_apply_mem x))
  intro w hw
  rw [← map_sub,flow_symm hc hb ht]
  exact Submodule.starProjection_inner_eq_zero x _ (h.maps t ht _ hw)

theorem Stable.reduce (hf : FiniteDimensional ℝ (Band G Δ p)) (hx : x ∈ H)
    (hz : ∀ d ≤ p, ∀ y ∈ H, Eigen G Δ d y → ⟪y,x⟫_ℝ = 0) :
    x ∈ (Band G Δ p)ᗮ := by
  let _ : CompleteSpace H := h.closed.completeSpace_coe
  have ha (d : ℝ) (hd : d ≤ p) (y : Space G Δ) (hy : Eigen G Δ d y) :
      ⟪y,x⟫_ℝ = 0 := by
    have he : Eigen G Δ d (H.starProjection y) := by
      intro t ht
      rw [← h.project hc hb ht,hy t ht,map_smul]
    have hl := Submodule.inner_left_of_mem_orthogonal hx (H.sub_starProjection_mem_orthogonal y)
    rwa [inner_sub_left,hz d hd _ (H.starProjection_apply_mem y) he,sub_zero] at hl
  let b := modes hc hb hf
  have hzero (i) : b.component x i = 0 := by
    rw [Modes.component,ha _ (b.range i).2 _ (b.law i),zero_smul]
  simpa only [hzero,Finset.sum_const_zero,sub_zero] using (b.residual x).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
