module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Jensen

/-! Projection onto a tangent plane is nonexpanding. On a small cap it
loses at most the squared cap radius in the squared chord estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open Submodule

variable {δ κ A : ℝ}

abbrev Tangent (a : Spin N) := (ℝ ∙ a.val)ᗮ

theorem tangent_dim (a : Spin N) :
    (Module.finrank ℝ (Tangent a) : ℝ) / 2 = d N := by
  have hn := (ℝ ∙ a.val).finrank_add_finrank_orthogonal
  have ha : a.val ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere a).trans_ne one_ne_zero)
  rw [finrank_span_singleton ha,finrank_euclideanSpace_fin] at hn
  change (Module.finrank ℝ (ℝ ∙ a.val)ᗮ : ℝ) / 2 = ((N.val:ℝ)-1)/2
  have he := congrArg (fun k : ℕ => (k : ℝ)) hn
  push_cast at he
  linarith

def project (a : Spin N) (A : ℝ) : C(Spin N,Tangent a) :=
  ⟨fun x => Real.sqrt A • (Tangent a).orthogonalProjectionOnto x.val,
    (continuous_const (y := Real.sqrt A)).fun_smul ((Tangent a).orthogonalProjectionOnto.continuous.comp continuous_subtypeVal)⟩

theorem project_sq (a x y : Spin N) (hA : 0 ≤ A) :
    ‖project a A x - project a A y‖^2 =
      A * ‖(Tangent a).orthogonalProjectionOnto (x.val-y.val)‖^2 := by
  change ‖Real.sqrt A • (Tangent a).orthogonalProjectionOnto x.val -
    Real.sqrt A • (Tangent a).orthogonalProjectionOnto y.val‖^2 = _
  rw [← smul_sub, ← map_sub, norm_smul, mul_pow, Real.norm_eq_abs,sq_abs,Real.sq_sqrt hA]

theorem project_le (a x y : Spin N) (hA : 0 ≤ A) :
    ‖project a A x - project a A y‖^2 ≤ A * dist x y ^ 2 := by
  rw [project_sq a x y hA]
  change _ ≤ A * dist x.val y.val ^ 2
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((Tangent a).norm_orthogonalProjectionOnto_apply_le _) _) hA

theorem axial_le (a x y : Spin N) (hx : dist x a ≤ δ) (hy : dist y a ≤ δ) :
    |⟪a.val,x.val-y.val⟫_ℝ| ≤ δ * ‖x.val-y.val‖ := by
  have hu (s : Spin N) (hs : dist s a ≤ δ) :
      |⟪a.val-s.val,x.val-y.val⟫_ℝ| ≤ δ * ‖x.val-y.val‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ((dist_eq_norm s.val a.val).ge.trans hs) (norm_nonneg _)
  have hxy : 2*⟪a.val,x.val-y.val⟫_ℝ =
      ⟪a.val-x.val,x.val-y.val⟫_ℝ + ⟪a.val-y.val,x.val-y.val⟫_ℝ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,real_inner_comm x.val y.val]
    ring
  have h := (abs_add_le _ _).trans (add_le_add (hu x hx) (hu y hy))
  rw [← hxy,abs_mul,abs_of_pos two_pos] at h
  linarith

theorem project_ge (a x y : Spin N) (hA : 0 ≤ A)
    (hx : dist x a ≤ δ) (hy : dist y a ≤ δ) :
    A * (1-δ^2) * dist x y ^ 2 ≤ ‖project a A x - project a A y‖^2 := by
  have he := norm_sq_eq_add_norm_sq_starProjection (x.val-y.val) (ℝ ∙ a.val)
  rw [starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere a), norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at he
  have hl := pow_le_pow_left₀ (abs_nonneg _) (axial_le a x y hx hy) 2
  rw [project_sq a x y hA,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  change (1-δ^2)*dist x.val y.val ^ 2 ≤ ‖(Tangent a).starProjection (x.val-y.val)‖^2
  rw [dist_eq_norm]
  linarith only [he,hl]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
