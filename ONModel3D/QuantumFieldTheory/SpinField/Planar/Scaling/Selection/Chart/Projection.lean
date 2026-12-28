module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Reserve
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Realize the radial coordinate map by measured scalar templates and preserve every weaker restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Set Module
open scoped Classical InnerProductSpace

variable {G U I κ : Type*} {T : ℝ → Type*} [Fintype κ]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]

def projection (a : κ → I →₀ ℝ) (Z : I → U →L[ℝ] ℝ) : U →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun i => (a i).sum fun j x => x • Z j

omit [Fintype κ] in
theorem projection_apply (a : κ → I →₀ ℝ) (Z : I → U →L[ℝ] ℝ) (x : U) (i : κ) :
    projection a Z x i = (a i).sum fun j c => c * Z j x := by
  change ((a i).sum fun j c => c • Z j) x = _
  simp only [Finsupp.sum,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

theorem restricts (a : κ → I →₀ ℝ) (Z : I → U →L[ℝ] ℝ)
    (R : ∀ r, U →L[ℝ] T r) (hR : ∀ r ∈ Ioc (0:ℝ) 1, ‖R r‖ ≤ 1)
    (hZ : ∀ r ∈ Ioc (0:ℝ) 1, ∀ j, ∃ L : T r →L[ℝ] ℝ, L.comp (R r) = Z j) :
    Residue.Restricts (projection a Z) R := by
  intro r hr
  choose L hL using hZ r hr
  refine ⟨hR r hr,projection a L,?_⟩
  ext x i
  rw [ContinuousLinearMap.comp_apply,projection_apply,projection_apply]
  simp only [← ContinuousLinearMap.comp_apply,hL]

omit [Fintype κ] in
/-- Read the coordinates of a finite-dimensional subspace from the same finite
template combinations on every table. No orthogonality of the templates is needed. -/
theorem readout {W : Submodule ℝ G} (a : κ → I →₀ ℝ) (Z : I → U →L[ℝ] ℝ)
    (A : W →L[ℝ] U) (J : W ≃L[ℝ] (κ → ℝ)) (u : I → G)
    (h : ∀ j x, Z j (A x) = ⟪u j,x.val⟫_ℝ)
    (he : ∀ x i, J x i = ⟪(a i).sum (fun j c => c • u j),x.val⟫_ℝ) :
    (projection a Z).comp A = J.toContinuousLinearMap := by
  ext x i
  change projection a Z (A x) i = J x i
  rw [projection_apply,he]
  simp only [Finsupp.sum,sum_inner,real_inner_smul_left,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end
