module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Translation.Definition
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Density of common eigenvectors from compact invariant operators -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge
open Module.End
open scoped InnerProductSpace

/-- A nonzero compact symmetric operator supported in each nonzero invariant
closed subspace forces the common eigenvectors to span a dense subspace. -/
theorem total_of_invariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : Subgroup (Motion H)) (hd : ∀ u v : D, Commute u.val v.val)
    (h : ∀ E : Submodule ℂ H, E ≠ ⊥ → IsClosed (E : Set H) →
      (∀ u : D, ∀ x ∈ E, u.val x ∈ E) →
      ∃ A : H →L[ℂ] H, IsCompactOperator A ∧ A.IsSymmetric ∧ A ≠ 0 ∧
        (∀ x, A x ∈ E) ∧ ∀ u : D, ∀ x, u.val (A x) = A (u.val x)) :
    Dense (Submodule.span ℂ (eig D) : Set H) := by
  let K := Submodule.span ℂ (eig D)
  have hspan (u : D) : K ≤ K.comap u.val.toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨z,hz⟩ := hx u
    change u.val x ∈ K
    rw [hz]
    exact K.smul_mem z (Submodule.subset_span hx)
  have hinv (u : D) (x : H) (hx : x ∈ Kᗮ) : u.val x ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro y hy
    have hw : (u⁻¹ : D).val y ∈ K := hspan u⁻¹ hy
    have hi := u.val.inner_map_map ((u⁻¹ : D).val y) x
    change ⟪u.val (u.val.symm y), u.val x⟫_ℂ = ⟪u.val.symm y,x⟫_ℂ at hi
    rw [u.val.apply_symm_apply] at hi
    exact hi.trans (Submodule.inner_right_of_mem_orthogonal hw hx)
  have hK : Kᗮ = ⊥ := by
    by_contra hne
    obtain ⟨A,hAc,hAs,hA,hrange,hcomm⟩ := h Kᗮ hne K.isClosed_orthogonal hinv
    have hspec : ∃ μ : ℂ, μ ≠ 0 ∧ HasEigenvalue A.toLinearMap μ := by
      by_contra hc
      apply hA
      apply (A.eq_zero_of_forall_hasEigenvalue_eq_zero hAc hAs).mp
      intro μ hμ
      by_contra hμ₀
      exact hc ⟨μ,hμ₀,hμ⟩
    obtain ⟨μ,hμ₀,hμ⟩ := hspec
    let G := eigenspace A.toLinearMap μ
    have : FiniteDimensional ℂ G := A.finite_dimensional_eigenspace hAc μ hμ₀
    have hG (u : D) (x : H) (hx : x ∈ G) : u.val x ∈ G := by
      apply mem_eigenspace_iff.mpr
      change A (u.val x) = μ • u.val x
      rw [← hcomm u x, show A x = μ • x from mem_eigenspace_iff.mp hx, map_smul]
    have hGE : G ≤ Kᗮ := by
      intro x hx
      have hv := Kᗮ.smul_mem μ⁻¹ (hrange x)
      rw [show A x = μ • x from mem_eigenspace_iff.mp hx, smul_smul,
        inv_mul_cancel₀ hμ₀, one_smul] at hv
      exact hv
    obtain ⟨x,hx,hx₀,hex⟩ := common D hd G hμ hG
    have hxK : x ∈ K := Submodule.subset_span hex
    exact hx₀ (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxK (hGE hx)))
  change Dense (K : Set H)
  rw [dense_iff_closure_eq, ← K.topologicalClosure_coe, ← K.orthogonal_orthogonal_eq_closure,
    hK, Submodule.bot_orthogonal_eq_top, Submodule.top_coe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
