module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
public import UniqueCFT.Conformal.Kelvin.Test
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Composing a placement with a dilation or inversion -/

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

namespace Placement

theorem identity (K : Kernel 2) : Placement K id (fun _ => 1) where
  continuous := continuousOn_id
  weight := continuousOn_const
  bounds := ⟨1,one_pos,by simp⟩
  covariant := by intros; simp

private theorem post_bounds (hp : Placement K F φ) {G : Point 2 → Point 2} {U V : ℝ}
    (hu : 0 < U) (hv : 0 < V)
    (hul : ∀ x ∈ region, ∀ y ∈ region, dist (F x) (F y) ≤ U * dist (G x) (G y))
    (hvl : ∀ x ∈ region, ∀ y ∈ region, dist (G x) (G y) ≤ V * dist (F x) (F y)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ region, ∀ y ∈ region,
      dist x y ≤ L * dist (G x) (G y) ∧ dist (G x) (G y) ≤ L * dist x y := by
  obtain ⟨L,hL,hb⟩ := hp.bounds
  refine ⟨max (L*U) (V*L), by positivity, fun x hx y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb x hx y hy
  constructor
  · refine h₁.trans ((mul_le_mul_of_nonneg_left (hul x hx y hy) hL.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg
  · refine (hvl x hx y hy).trans ((mul_le_mul_of_nonneg_left h₂ hv.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

theorem dilate (hc : Conformal K Δ) (hp : Placement K F φ) (ha : 0 < a) :
    Placement K (fun x => a • F x) (fun x => a^Δ * φ x) where
  continuous := hp.continuous.const_smul a
  weight := hp.weight.const_mul _
  bounds := by
    refine hp.post_bounds (inv_pos.mpr ha) ha ?_ ?_
    · intro x _ y _
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ha,inv_mul_cancel_left₀ ha.ne']
    · intro x _ y _
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ha]
  covariant := fun _ l _ hy he => (hp.magnified hc ha l hy he).symm

private theorem inversion_lipschitz {s : Set (Point 2)} (hs : IsCompact s)
    (ho : ∀ x ∈ s, x ≠ 0) :
    ∃ U : ℝ, 0 < U ∧ ∀ x ∈ s, ∀ y ∈ s, dist (inversion x) (inversion y) ≤ U * dist x y := by
  have hloc : LocallyLipschitzOn s inversion := by
    intro x hx
    have h : ContDiffAt ℝ 1 inversion x :=
      (UniqueCFT.Kelvin.inv_smooth (ho x hx)).of_le (by simp)
    obtain ⟨L,t,ht,hl⟩ := h.exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  exact ⟨(L:ℝ)+1,by positivity,fun x hx y hy => (hL.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)⟩

theorem invert (hc : Conformal K Δ) (hp : Placement K F φ)
    (hne : ∀ x ∈ region, F x ≠ 0) :
    Placement K (inversion ∘ F) (fun x => radius (F x)^(-2*Δ) * φ x) := by
  have he : ∀ x ∈ F '' region, x ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hne x hx
  have hi : ContinuousOn inversion (F '' region) :=
    fun x hx => (inv_continuousAt (he x hx)).continuousWithinAt
  have hi' := hi.comp hp.continuous (Set.mapsTo_image _ _)
  refine ⟨hi', ?_, ?_, ?_⟩
  · exact ((continuous_radius.comp_continuousOn hp.continuous).rpow_const
      (fun x hx => Or.inl (radius_pos (hne x hx)).ne')).mul hp.weight
  · obtain ⟨V,hV,hv⟩ := inversion_lipschitz
      (region_compact.image_of_continuousOn hp.continuous) he
    have hn : ∀ x ∈ (inversion ∘ F) '' region, x ≠ 0 := by
      rintro _ ⟨x,hx,rfl⟩
      exact inv_ne (hne x hx)
    obtain ⟨U,hU,hu⟩ := inversion_lipschitz (region_compact.image_of_continuousOn hi') hn
    refine hp.post_bounds hU hV ?_ (fun x hx y hy =>
      hv _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy))
    intro x hx y hy
    simpa only [Function.comp_apply, inv_twice] using
      hu _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)
  · intro m l y hy hmem
    have hinj : Function.Injective (F ∘ y) := fun i j hij =>
      hy (hp.injOn (hmem i) (hmem j) hij)
    have h₀ : ∀ i, F (y i) ≠ 0 := fun i => hne _ (hmem i)
    have hK : K m l ((inversion ∘ F) ∘ y) =
        (∏ i, radius (F (y i))^(2*Δ)) * K m l (F ∘ y) :=
      (hc m l _ hinj).2 h₀
    have hW : (∏ i, radius (F (y i))^(-2*Δ)) * (∏ i, radius (F (y i))^(2*Δ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← Real.rpow_add (radius_pos (h₀ i)), show -2*Δ + 2*Δ = 0 by ring, Real.rpow_zero]
    rw [hp.covariant _ _ _ hy hmem, Finset.prod_mul_distrib, hK, mul_mul_mul_comm,
      hW, one_mul]

end Placement

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
