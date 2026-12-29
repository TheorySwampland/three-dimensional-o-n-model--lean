module

public import UniqueCFT.Geometry.Wedge.Conjugate
public import Mathlib.Algebra.Group.Subgroup.Defs

/-! An overlap algebra detects a charged operator by its products against
adjoints of local eigenoperators of the same charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Geometry.Wedge (Motion)
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Subgroup (Motion H)} {χ : D → ℂ} {M N L : VonNeumannAlgebra H}

theorem overlap_mem (hMN : M ≤ N) (hML : M ≤ L)
    (hfixed : ∀ X ∈ N, (∀ u : D, u.val.conjStarAlgEquiv X = X) → X ∈ L)
    (hχ : ∀ u, ‖χ u‖ = 1)
    (hsupp : ∀ x : H, (∀ X ∈ M, (∀ u : D, u.val.conjStarAlgEquiv X = χ u • X) →
      star X x = 0) → x = 0)
    {Y : H →L[ℂ] H} (hY : Y ∈ N) (hYχ : ∀ u : D, u.val.conjStarAlgEquiv Y = χ u • Y) :
    Y ∈ L := by
  rw [← L.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro B hB
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.ext
  intro x
  change (B * Y - Y * B) x = 0
  apply hsupp
  intro X hX hXχ
  have hXY : star X * Y ∈ L := by
    apply hfixed _ (mul_mem (star_mem (hMN hX)) hY)
    intro u
    have hnorm : star (χ u) * χ u = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hχ u]
      simp
    rw [map_mul, map_star, hXχ u, hYχ u, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      hnorm, one_smul]
  have h₁ := VonNeumannAlgebra.mem_commutant_iff.mp hB (star X) (hML (star_mem hX))
  have h₂ := VonNeumannAlgebra.mem_commutant_iff.mp hB (star X * Y) hXY
  have he : star X * (B * Y) = star X * (Y * B) := by
    rw [← mul_assoc (star X) B Y, h₁, mul_assoc B (star X) Y, ← h₂, mul_assoc]
  rw [← mul_apply_eq_comp, mul_sub, he, sub_self]
  rfl

/-- The projection onto the common kernel of the adjoints is in the
original algebra, and annihilates every charged range. -/
theorem joint_kernel_of_projection
    (hzero : ∀ Q ∈ M, IsStarProjection Q →
      (∀ X ∈ M, (∀ u : D, u.val.conjStarAlgEquiv X = χ u • X) →
        ∀ x : H, Q (X x) = 0) → Q = 0) :
    ∀ x : H, (∀ X ∈ M, (∀ u : D, u.val.conjStarAlgEquiv X = χ u • X) →
      star X x = 0) → x = 0 := by
  let A := {X : H →L[ℂ] H // X ∈ M ∧ ∀ u : D, u.val.conjStarAlgEquiv X = χ u • X}
  let K : Submodule ℂ H := ⨅ X : A, (star X.val).ker
  have hk : ∀ v : H, v ∈ K ↔ ∀ X : A, star X.val v = 0 := by
    intro v
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hc : IsClosed (K : Set H) := by
    rw [show (K : Set H) = ⋂ X : A, ((star X.val).ker : Set H) from Submodule.coe_iInf _]
    exact isClosed_iInter fun X => (star X.val).isClosed_ker
  have : CompleteSpace K := hc.completeSpace_coe
  have hP : K.starProjection ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    intro B hB
    rw [Module.End.mem_invtSubmodule, Submodule.range_starProjection]
    intro v hv
    apply (hk _).mpr
    intro X
    have he := VonNeumannAlgebra.mem_commutant_iff.mp hB _ (star_mem X.property.1)
    change star X.val (B v) = _
    rw [← mul_apply_eq_comp, he, mul_apply_eq_comp, (hk _).mp hv X, map_zero]
  have hkill (X : H →L[ℂ] H) (hX : X ∈ M)
      (hχX : ∀ u : D, u.val.conjStarAlgEquiv X = χ u • X) (v : H) :
      K.starProjection (X v) = 0 := by
    change X v ∈ K.starProjection.ker
    rw [Submodule.ker_starProjection, Submodule.mem_orthogonal]
    intro x hx
    have he := (hk _).mp hx (⟨X,hX,hχX⟩ : A)
    change star X x = 0 at he
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, he,
      inner_zero_left]
  have hvanish := hzero _ hP isStarProjection_starProjection hkill
  intro x hx
  have hxK : x ∈ K := (hk _).mpr fun X => hx X.val X.property.1 X.property.2
  have he := K.starProjection_eq_self_iff.mpr hxK
  rw [hvanish] at he
  exact he.symm

theorem joint_kernel_of_annihilator
    (hzero : ∀ Q ∈ M,
      (∀ X ∈ M, (∀ u : D, u.val.conjStarAlgEquiv X = χ u • X) →
        ∀ x : H, Q (X x) = 0) → Q = 0) :
    ∀ x : H, (∀ X ∈ M, (∀ u : D, u.val.conjStarAlgEquiv X = χ u • X) →
      star X x = 0) → x = 0 :=
  joint_kernel_of_projection (fun Q hQ _ hkill => hzero Q hQ hkill)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
