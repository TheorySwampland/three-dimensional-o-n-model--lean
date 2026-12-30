module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Extend
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The norm-preserving extension is positive. Adding either of its
components to the opposite state gives one positive form dominating
both vector states, at mass at most one plus the original error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align

open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y : H} {g : A × A →L[ℂ] ℂ} {ε : ℝ}

private theorem positive [Nontrivial A] (hε : 0 ≤ ε) (hg : ‖g‖ ≤ ε)
    (h₁ : g 1 = ε) : Monotone g := by
  apply ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr
  have hn := g.le_opNorm (1 : A × A)
  rw [h₁,Complex.norm_real,Real.norm_of_nonneg hε,CStarRing.norm_one,mul_one] at hn
  rw [h₁,le_antisymm hg hn]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem norm_eq (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : H) (a : A) :
    expect x (π (star a * a)) = ((‖π a x‖^2 : ℝ) : ℂ) := by
  rw [map_mul,map_star,expect_star_mul,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

/-- One common functional, without separate choices of purifications. -/
theorem dominates [Nontrivial A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hx : ‖x‖ = 1)
    (hε : 0 ≤ ε) (hg : ‖g‖ ≤ ε) (h₁ : g 1 = ε)
    (hd : ∀ a, g (a,-a) = expect x (π a) - expect y (π a)) :
    ∃ f : A →ₚ[ℂ] ℂ, (f 1).re ≤ 1+ε ∧
      (∀ a, ‖π a x‖^2 ≤ (f (star a * a)).re) ∧
      (∀ a, ‖π a y‖^2 ≤ (f (star a * a)).re) := by
  let l := (expect x).comp π.toLinearMap + g.toLinearMap.comp (LinearMap.inr ℂ A A)
  have he (a : A) : l a = expect x (π a) + g (0,a) := rfl
  have he' (a : A) : l a = expect y (π a) + g (a,0) := by
    have h := hd a
    rw [show (a,-a) = (a,(0:A)) - (0,a) by simp,map_sub] at h
    rw [he]
    exact sub_eq_sub_iff_add_eq_add.mp h.symm |>.trans (add_comm _ _)
  have h₀ := positive hε hg h₁
  have hl (a : A) : 0 ≤ g (0,star a*a) := by
    rw [← map_zero g]
    exact h₀ (show (0,0) ≤ (0,star a*a) from ⟨le_rfl,star_mul_self_nonneg a⟩)
  have hr (a : A) : 0 ≤ g (star a*a,0) := by
    rw [← map_zero g]
    exact h₀ (show (0,0) ≤ (star a*a,0) from ⟨star_mul_self_nonneg a,le_rfl⟩)
  have hm : Monotone l := by
    refine (monotone_iff_map_nonneg _).mpr fun a ha => ?_
    let b := CFC.sqrt a
    have hb : star b * b = a := by
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
      exact CFC.sqrt_mul_sqrt_self a ha
    rw [← hb,he,norm_eq]
    exact add_nonneg (Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩) (hl b)
  refine ⟨⟨l,hm⟩,?_,fun a => ?_,fun a => ?_⟩
  · change (l 1).re ≤ _
    rw [he,map_one,expect_apply,one_apply_eq_self,Complex.add_re]
    have hv : (inner ℂ x x).re = 1 := by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
      rw [hx,one_pow] at h
      exact h
    rw [hv]
    refine add_le_add le_rfl ((Complex.re_le_norm _).trans ((g.le_opNorm _).trans ?_))
    simpa only [Prod.norm_def,norm_zero,CStarRing.norm_one,max_eq_right zero_le_one,mul_one] using hg
  · change _ ≤ (l (star a*a)).re
    rw [he,norm_eq,Complex.add_re,Complex.ofReal_re]
    exact le_add_of_nonneg_right (Complex.nonneg_iff.mp (hl a)).1
  · change _ ≤ (l (star a*a)).re
    rw [he',norm_eq,Complex.add_re,Complex.ofReal_re]
    exact le_add_of_nonneg_right (Complex.nonneg_iff.mp (hr a)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align
end
