module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Map
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-! The two contractions from a common representation give an
operator in the commutant. Its overlap with the original vectors
is within twice the error of one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {x y : H} {ε : ℝ}

private theorem overlap {U V : K →L[ℂ] H} {w : K}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (hw : ‖w‖^2 ≤ 1+ε) (h₁ : U w = x) (h₂ : V w = y) :
    1-2*ε ≤ (⟪x,U (adjoint V y)⟫_ℂ).re := by
  let a := adjoint U x
  let b := adjoint V y
  have ha : ‖a‖ ≤ 1 :=
    ((adjoint U).le_of_opNorm_le ((adjoint.norm_map U).trans_le hu) x).trans_eq
      (by rw [hx,one_mul])
  have hb : ‖b‖ ≤ 1 :=
    ((adjoint V).le_of_opNorm_le ((adjoint.norm_map V).trans_le hv) y).trans_eq
      (by rw [hy,one_mul])
  have h₃ : (⟪a+b,w⟫_ℂ).re = 2 := by
    dsimp only [a,b]
    rw [inner_add_left,adjoint_inner_left,adjoint_inner_left,h₁,h₂,Complex.add_re]
    have h₄ : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have h₅ : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [h₄,h₅,hx,hy]
    norm_num
  have h₆ : 2 ≤ ‖a+b‖*‖w‖ := (h₃.symm.trans_le (Complex.re_le_norm _)).trans
    (norm_inner_le_norm _ _)
  have h₇ : ‖a+b‖^2 = ‖a‖^2 + 2 * (⟪a,b⟫_ℂ).re + ‖b‖^2 := norm_add_sq (𝕜 := ℂ) a b
  rw [← adjoint_inner_left]
  change 1-2*ε ≤ (⟪a,b⟫_ℂ).re
  linarith only [h₆,h₇,hw,sq_nonneg (‖a+b‖-2*‖w‖),
    pow_le_one₀ (norm_nonneg _) ha (n := 2),pow_le_one₀ (norm_nonneg _) hb (n := 2)]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {f : A →ₚ[ℂ] ℂ}

theorem common (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : (f 1).re ≤ 1+ε)
    (h₁ : ∀ a, ‖π a x‖^2 ≤ (f (star a * a)).re)
    (h₂ : ∀ a, ‖π a y‖^2 ≤ (f (star a * a)).re) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ (∀ a, π a * T = T * π a) ∧
      1-2*ε ≤ (⟪x,T y⟫_ℂ).re := by
  obtain ⟨U,hu,hU,hU'⟩ := contract π f x h₁
  obtain ⟨V,hv,hV,hV'⟩ := contract π f y h₂
  refine ⟨U ∘L adjoint V,?_,fun a => ?_,overlap hx hy hu hv ((start_norm f).trans_le hm) hU hV⟩
  · exact (opNorm_comp_le _ _).trans (by
      rw [adjoint.norm_map]
      exact (mul_le_mul_of_nonneg_right hu (norm_nonneg V)).trans (by rwa [one_mul]))
  have he := congrArg (fun L => adjoint L) (hV' (star a))
  simp only [map_star,star_eq_adjoint,adjoint_comp,adjoint_adjoint] at he
  change π a ∘L (U ∘L adjoint V) = (U ∘L adjoint V) ∘L π a
  rw [← comp_assoc,hU',comp_assoc,← he,comp_assoc]

attribute [local instance] closed

theorem contraction [Nontrivial H] {M : VonNeumannAlgebra H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hε : 0 ≤ ε) (h : Close M x y ε) :
    ∃ T ∈ M.commutant, ‖T‖ ≤ 1 ∧ 1-2*ε ≤ (⟪x,T y⟫_ℂ).re := by
  let := CStarAlgebra.spectralOrder M.toStarSubalgebra
  let := CStarAlgebra.spectralOrderedRing M.toStarSubalgebra
  obtain ⟨g,hg,hg₁,hg₂⟩ := extension hx hε h
  obtain ⟨f,hf,h₁,h₂⟩ := dominates M.toStarSubalgebra.subtype hx hε hg hg₁ hg₂
  obtain ⟨T,hT,hc,ho⟩ := common (f := f) M.toStarSubalgebra.subtype hx hy hf h₁ h₂
  exact ⟨T,VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => hc ⟨a,ha⟩,hT,ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align
end
