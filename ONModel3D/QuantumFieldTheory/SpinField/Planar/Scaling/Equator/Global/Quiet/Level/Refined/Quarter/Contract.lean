module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Bound
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Turn the extra mass in a common positive functional into a
vector error. No unitary extension of the contraction is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

open Read.Mix (expect_smul)
variable {R C δ : ℝ}

private theorem distance {S T : K →L[ℂ] H} {w : K}
    (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1) (hx : S w = x) (hy : T w = y)
    (hw : ‖w‖^2 ≤ ‖y‖^2 + ε) : ‖x - S (adjoint T y)‖^2 ≤ ε := by
  have hh : ‖adjoint T y‖ ≤ ‖y‖ :=
    ((adjoint T).le_of_opNorm_le ((adjoint.norm_map T).trans_le ht) y).trans_eq (one_mul _)
  have hi : (⟪w,adjoint T y⟫_ℂ).re = ‖y‖^2 := by
    rw [adjoint_inner_right,hy]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have he : ‖w - adjoint T y‖^2 ≤ ε := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    change ‖w‖^2 - 2*(⟪w,adjoint T y⟫_ℂ).re + ‖adjoint T y‖^2 ≤ ε
    linarith only [hw,hi,pow_le_pow_left₀ (norm_nonneg _) hh 2]
  have h := S.le_of_opNorm_le hs (w-adjoint T y)
  rw [map_sub,hx,one_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans he

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {f : A →ₚ[ℂ] ℂ}

theorem common (hf : (f 1).re ≤ ‖y‖^2 + ε) (h₁ : ∀ a, ‖π a x‖^2 ≤ (f (star a*a)).re)
    (h₂ : ∀ a, ‖π a y‖^2 ≤ (f (star a*a)).re) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ (∀ a, π a * T = T * π a) ∧ ‖x-T y‖^2 ≤ ε := by
  obtain ⟨U,hu,hU,hU'⟩ := contract π f x h₁
  obtain ⟨V,hv,hV,hV'⟩ := contract π f y h₂
  refine ⟨U ∘L adjoint V,?_,fun a => ?_,distance hu hv hU hV ((start_norm f).trans_le hf)⟩
  · refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg V)).trans (by rwa [one_mul])
  have he := congrArg (fun L => adjoint L) (hV' (star a))
  simp only [map_star,star_eq_adjoint,adjoint_comp,adjoint_adjoint] at he
  change π a ∘L (U ∘L adjoint V) = (U ∘L adjoint V) ∘L π a
  rw [← comp_assoc,hU',comp_assoc,← he,comp_assoc]

attribute [local instance] Read.Align.closed

theorem Square.prepare [Nontrivial H] (h : Square M Ω x C) (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hR : 1 ≤ R) (hδ : 0 < δ) (hc : C ≤ 2*δ*R) (hC : 0 ≤ C) :
    ∃ T ∈ M.commutant, ‖T‖ ≤ R ∧ ‖x-T Ω‖ ≤ δ := by
  let := CStarAlgebra.spectralOrder M.toStarSubalgebra
  let := CStarAlgebra.spectralOrderedRing M.toStarSubalgebra
  have hr := zero_lt_one.trans_le hR
  have hu : C^2 ≤ 4*δ^2*R^2 := by
    linarith only [pow_le_pow_left₀ hC hc 2]
  have hf : 0 ≤ R^2-1+δ^2 :=
    add_nonneg (sub_nonneg.mpr (one_le_pow₀ hR)) (sq_nonneg _)
  obtain ⟨g,hg,hg₁,hg₂⟩ := Read.Align.extension hx hf (h.close hx hΩ (sq_pos_of_pos hδ) hu)
  obtain ⟨f,hm,h₁,h₂⟩ := Read.Align.dominates M.toStarSubalgebra.subtype hx hf hg hg₁ hg₂
  have he : (f 1).re ≤ ‖(R:ℂ) • Ω‖^2 + δ^2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,hΩ,mul_one]
    linarith only [hm]
  obtain ⟨T,ht,ha,hd⟩ := common (f := f) M.toStarSubalgebra.subtype he h₁ h₂
  have hT : T ∈ M.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha' => ha ⟨a,ha'⟩
  refine ⟨(R:ℂ) • T,M.commutant.toStarSubalgebra.smul_mem hT _,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ht
  rw [map_smul] at hd
  exact le_of_sq_le_sq hd hδ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
