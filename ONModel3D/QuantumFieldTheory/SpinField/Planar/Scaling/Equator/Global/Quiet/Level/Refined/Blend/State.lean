module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dilute the common dominating functional with the reference
state. When the mixing parameter is small, the resulting GNS
contraction is closer to the identity on the reference vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {f : A →ₚ[ℂ] ℂ}
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

structure Majorant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω x : H)
    (ε t : ℝ) (f : A →ₚ[ℂ] ℂ) : Prop where
  mass : (f 1).re ≤ 1+t*ε
  first : ∀ a, ‖π a Ω‖^2 ≤ (f (star a*a)).re
  second : ∀ a, (1-t)*‖π a Ω‖^2 + t*‖π a x‖^2 ≤ (f (star a*a)).re

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_eq (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : H) (a : A) :
    expect x (π (star a * a)) = ((‖π a x‖^2 : ℝ) : ℂ) := by
  rw [map_mul,map_star,expect_star_mul,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem dilute (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hΩ : ‖Ω‖ = 1)
    (hf : (f 1).re ≤ 1+ε) (h₁ : ∀ a, ‖π a Ω‖^2 ≤ (f (star a*a)).re)
    (h₂ : ∀ a, ‖π a x‖^2 ≤ (f (star a*a)).re) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ g, Majorant π Ω x ε t g := by
  let l := (((1-t:ℝ):ℂ) • (expect Ω).comp π.toLinearMap) + (t:ℂ) • f.toLinearMap
  have he (a : A) : l a = ((1-t:ℝ):ℂ)*expect Ω (π a) + t*f a := rfl
  have hr (a : A) : (l a).re = (1-t)*(expect Ω (π a)).re + t*(f a).re := by
    rw [he,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have hm : Monotone l := by
    refine (monotone_iff_map_nonneg _).mpr fun a ha => ?_
    let b := CFC.sqrt a
    have hb : star b * b = a := by
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
      exact CFC.sqrt_mul_sqrt_self a ha
    rw [← hb,he,norm_eq]
    have h₃ : (0:ℂ) ≤ ((1-t:ℝ):ℂ) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hu,rfl⟩
    have h₄ : (0:ℂ) ≤ (t:ℂ) := Complex.nonneg_iff.mpr ⟨ht.le,rfl⟩
    exact add_nonneg (mul_nonneg h₃ (Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩))
      (mul_nonneg h₄ (f.map_nonneg (star_mul_self_nonneg _)))
  refine ⟨⟨l,hm⟩,?_,fun a => ?_,fun a => ?_⟩
  · change (l 1).re ≤ _
    rw [hr,map_one,expect_apply,one_apply_eq_self,show (⟪Ω,Ω⟫_ℂ).re = ‖Ω‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) Ω,hΩ]
    linarith only [mul_le_mul_of_nonneg_left hf ht.le]
  · change _ ≤ (l _).re
    rw [hr,norm_eq,Complex.ofReal_re]
    linarith only [mul_le_mul_of_nonneg_left (h₁ a) ht.le]
  change _ ≤ (l _).re
  rw [hr,norm_eq,Complex.ofReal_re]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h₂ a) ht.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
