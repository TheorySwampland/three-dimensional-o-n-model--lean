module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Definition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Exterior rotations act on a primary in the ordinary real angular
representation. -/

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

variable {i j : Fin 3}

private theorem rotate (v : Space G Δ) (l : Fin n → Fin 2) (w : Config 2 n)
    (hij : i ≠ j) (t : ℝ) :
    value v l (plane i j t ∘ w) =
      Stress.Insertion.Radial.size Δ (image w) * ⟪v,state G Δ l (plane i j t ∘ image w)⟫ := by
  have hB := plane_orthogonal hij t
  have he : image (plane i j t ∘ w) = plane i j t ∘ image w := by
    funext k
    simp only [image,Function.comp_apply,← plane_mulVec,inv_spatial hB]
  have hs : Stress.Insertion.Radial.size Δ (plane i j t ∘ image w) =
      Stress.Insertion.Radial.size Δ (image w) := by
    simp only [Stress.Insertion.Radial.size,Function.comp_apply,← plane_mulVec,
      Stress.Geometry.radius_mulVec hB]
  rw [value,he,hs]

theorem derivative_angular (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (v : Primary G Δ d) (l : Fin n → Fin 2) (hw : Good (image w)) (hij : i ≠ j) :
    fderiv ℝ (value v.val l) w (Stress.Insertion.Radial.angular w i j) =
      value (J hc hb d hij v).val l w := by
  have hw₀ : plane i j 0 ∘ w = w := by funext i; simp
  have hx₀ : plane i j 0 ∘ image w = image w := by funext i; simp
  have hd : HasFDerivAt (value v.val l) (fderiv ℝ (value v.val l) w)
      (plane i j 0 ∘ w) := by
    rw [hw₀]
    exact (differentiable hc _ l hw).hasFDerivAt
  have he : HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) (image w))
      (plane i j 0 ∘ image w) := by
    rw [hx₀]
    exact state_deriv hc l hw
  have ha := (hasDerivAt_const (0:ℝ) v.val).inner ℝ
    (he.comp_hasDerivAt 0 (rotation_deriv i j (image w)))
  rw [inner_zero_left,add_zero] at ha
  have hh := hd.comp_hasDerivAt 0 (rotation_deriv i j w)
  rw [value,J_state hc hb hij _ _ hw]
  exact hh.unique ((ha.const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall (rotate _ l w hij)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
