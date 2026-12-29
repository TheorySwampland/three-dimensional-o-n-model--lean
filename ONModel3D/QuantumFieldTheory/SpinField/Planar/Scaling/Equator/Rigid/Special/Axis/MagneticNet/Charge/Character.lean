module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Translation.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average.Vector

/-! The character of an eigenvector and its behavior under charged operators. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Equator.Loop.Time.Light.Symmetry (eig)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Character (D : Subgroup (Motion H)) :=
  {χ : D → ℂ // (∀ u, ‖χ u‖ = 1) ∧ (∀ u v, χ (u * v) = χ u * χ v)}

variable {D : Subgroup (Motion H)}

def Has (χ : Character D) (x : H) : Prop :=
  ∀ u : D, u.val x = χ.val u • x

def Acts [CompleteSpace H] (χ : Character D) (A : H →L[ℂ] H) : Prop :=
  ∀ u : D, u.val.conjStarAlgEquiv A = χ.val u • A

def prod (χ φ : Character D) : Character D :=
  ⟨fun u => χ.val u * φ.val u,
    fun u => by rw [norm_mul, χ.property.1, φ.property.1, one_mul],
    fun u v => by
      change χ.val (u * v) * φ.val (u * v) = (χ.val u * φ.val u) * (χ.val v * φ.val v)
      rw [χ.property.2, φ.property.2]
      ring⟩

def inv (χ : Character D) : Character D :=
  ⟨fun u => conj (χ.val u),
    fun u => by rw [Complex.norm_conj, χ.property.1],
    fun u v => by
      change conj (χ.val (u * v)) = conj (χ.val u) * conj (χ.val v)
      rw [χ.property.2, map_mul]⟩

def ratio (ψ φ : Character D) : Character D :=
  prod ψ (inv φ)

theorem has_eig {x : H} (hx : x ∈ eig D) : ∃ χ : Character D, Has χ x := by
  by_cases hzero : x = 0
  · refine ⟨⟨fun _ => 1, by simp⟩, ?_⟩
    simp [Has, hzero]
  choose a ha using (show ∀ u : D, ∃ z : ℂ, u.val x = z • x from hx)
  refine ⟨⟨a, ?_, ?_⟩, ha⟩
  · intro u
    have h := congrArg (fun y : H => ‖y‖) (ha u)
    rw [u.val.norm_map, norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hzero) (h.symm.trans (one_mul _).symm)
  · intro u v
    apply smul_left_injective ℂ hzero
    calc
      a (u * v) • x = (u * v).val x := (ha (u * v)).symm
      _ = u.val (v.val x) := rfl
      _ = (a u * a v) • x := by rw [ha v, map_smul, ha u, smul_smul, mul_comm (a v)]

theorem inner_zero {ψ φ : Character D} {x y : H}
    (hx : Has ψ x) (hy : Has φ y) (hne : ψ ≠ φ) : ⟪x, y⟫_ℂ = 0 := by
  by_contra hinner
  apply hne
  apply Subtype.ext
  funext u
  have hprod : (conj (ψ.val u) * φ.val u) * ⟪x, y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simpa only [hx u, hy u, inner_smul_left, inner_smul_right, ← mul_assoc,
      mul_comm (φ.val u) (conj (ψ.val u))] using
      u.val.inner_map_map x y
  have hunit := mul_right_cancel₀ hinner (hprod.trans (one_mul _).symm)
  have hc := character_cancel (ψ.property.1 u)
  have hnon : conj (ψ.val u) ≠ 0 := by
    intro hn
    rw [hn, zero_mul] at hc
    exact zero_ne_one hc
  exact mul_left_cancel₀ hnon (hc.trans hunit.symm)

private theorem has_symm_apply {φ : Character D} {y : H} (hy : Has φ y) (u : D) :
    u.val.symm y = conj (φ.val u) • y := by
  apply u.val.injective
  rw [u.val.apply_symm_apply, map_smul, hy u, smul_smul,
    character_cancel (φ.property.1 u), one_smul]

variable [CompleteSpace H]

theorem element {ψ φ : Character D} {x y : H} (hx : Has ψ x) (hy : Has φ y)
    (A : H →L[ℂ] H) (u : D) :
    ⟪x, u.val.conjStarAlgEquiv A y⟫_ℂ = (ratio ψ φ).val u * ⟪x, A y⟫_ℂ := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  calc
    ⟪x, u.val (A (u.val.symm y))⟫_ℂ =
        ⟪u.val (u.val.symm x), u.val (A (u.val.symm y))⟫_ℂ := by
      rw [u.val.apply_symm_apply]
    _ = ⟪u.val.symm x, A (u.val.symm y)⟫_ℂ := u.val.inner_map_map _ _
    _ = _ := by
      rw [has_symm_apply hx, has_symm_apply hy, map_smul, inner_smul_left, inner_smul_right,
        starRingEnd_self_apply, ← mul_assoc]
      rfl

theorem Acts.apply {χ φ : Character D} {A : H →L[ℂ] H} {y : H}
    (hA : Acts χ A) (hy : Has φ y) : Has (prod χ φ) (A y) := by
  intro u
  have he := DFunLike.congr_fun (hA u) (u.val y)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, u.val.symm_apply_apply,
    smul_apply, hy u, map_smul, smul_smul] at he
  exact he

theorem Acts.star {χ : Character D} {A : H →L[ℂ] H} (hA : Acts χ A) :
    Acts (inv χ) (star A) := by
  intro u
  rw [map_star, hA u, star_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
end
