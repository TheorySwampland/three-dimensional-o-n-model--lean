module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Bridge

/-! # Four radial placements of a magnetic table and its mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Insertion.Radial (inv_ne inv_twice inv_radius inv_continuousAt)
open scoped Topology

namespace Transport

variable {K : Kernel 2} {Δ a A h : ℝ} {F : Point 2 → Point 2} {φ : Point 2 → ℝ}
    {x y : Point 2}

private theorem plane_dist_le (h : ℝ) (x y : Point 2) :
    dist (plane h x) (plane h y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i = 2
  · subst i
    have he : (plane h x - plane h y) 2 = -((x-y) 2) := by
      simp only [Pi.sub_apply, plane, Shell.plane, Function.update_self]
      ring
    rw [he,norm_neg]
    exact norm_le_pi_norm _ _
  · simpa only [Pi.sub_apply, plane, Shell.plane, Function.update_of_ne hi] using
      norm_le_pi_norm (x-y) i

theorem plane_dist (h : ℝ) (x y : Point 2) :
    dist (plane h x) (plane h y) = dist x y := by
  apply le_antisymm (plane_dist_le h x y)
  have ht := plane_dist_le h (plane h x) (plane h y)
  rwa [show plane h (plane h x) = x from Shell.plane_involutive h x,
    show plane h (plane h y) = y from Shell.plane_involutive h y] at ht

theorem plane_placement (hc : Conformal K Δ) (h : ℝ) :
    Placement K (plane h) (fun _ => 1) where
  continuous := (Isometry.of_dist_eq (plane_dist h)).continuous.continuousOn
  weight := continuousOn_const
  bounds := ⟨1,one_pos,fun _ _ _ _ => by simp only [plane_dist,one_mul,le_refl,and_self]⟩
  covariant := by
    intro m l y hy _
    have he := (hc m l y hy).1 _ ((2*h) • axis 2) 1 Shell.Plane.orthogonal one_pos
    simpa only [one_smul,Real.one_rpow,one_mul,Finset.prod_const_one,Function.comp_def,
      plane_frame] using he.symm

theorem inner_placement (hc : Conformal K Δ) (hA : 40 ≤ A) :
    Placement K (inner A) (innerWeight Δ A) := by
  have ha : 0 < A := by linarith
  simpa only [mul_one] using! (Placement.identity K).dilate hc (inv_pos.mpr ha)

theorem inner_invert_placement (hc : Conformal K Δ) (hA : 40 ≤ A) :
    Placement K (inversion ∘ inner A) (fun x => radius (inner A x)^(-2*Δ) * innerWeight Δ A x) :=
  (inner_placement hc hA).invert hc (fun _ hx => (inner_region hA hx).1)

theorem reflected_placement (hc : Conformal K Δ) (hA : 40 ≤ A) (h : ℝ) :
    Placement K (inner A ∘ plane h) (innerWeight Δ A) := by
  have ha : 0 < A := by linarith
  simpa only [mul_one] using! (plane_placement hc h).dilate hc (inv_pos.mpr ha)

theorem outer_placement (hc : Conformal K Δ) (hA : 40 ≤ A) (hh : 128 ≤ h) :
    Placement K (outer A h) (outerWeight Δ A h) := by
  have ha : 0 < A := by linarith
  have hb : 0 < h := by linarith
  have hu := (reflected_placement hc hA h).invert hc (fun _ hx => reflected_ne hA hh hx)
  have hv := hu.dilate hc (div_pos hb ha)
  change Placement K (outer A h) (fun x =>
    (h/A)^Δ * radius (inner A (plane h x))^(-2*Δ) * (A⁻¹)^Δ)
  simp only [mul_assoc]
  exact hv

theorem outer_invert_placement (hc : Conformal K Δ) (hA : 40 ≤ A) (hh : 128 ≤ h) :
    Placement K (inversion ∘ outer A h)
      (fun x => radius (outer A h x)^(-2*Δ) * outerWeight Δ A h x) :=
  (outer_placement hc hA hh).invert hc (fun _ hx => (outer_region hA hh hx).1)

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
