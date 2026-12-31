module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Small
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith

/-! On a disk commuting with the preparation, the square test is
automatic. This applies in both signs with the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open Refined.Quarter (Square)
open scoped ComplexOrder InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Y : H →L[ℂ] H} {C : ℝ}

theorem square (hY : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1) (hc : ‖Y‖ ≤ C) :
    Square M Ω (Y Ω) (2*C) := by
  intro A hA h₀ ha
  have hh := norm_inner_le_norm (𝕜 := ℂ) (Y Ω) (A (Y Ω))
  rw [hx,one_mul,← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp hY _ hA,
    mul_apply_eq_comp] at hh
  have hi : |(expect (Y Ω) A).re| ≤ C * ‖A Ω‖ := by
    rw [expect_apply,← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp hY _ hA,
      mul_apply_eq_comp]
    exact (Complex.abs_re_le_norm _).trans (hh.trans ((Y.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))))
  let B := CFC.sqrt A
  have hb : star B * B = A := by
    rw [show B = CFC.sqrt A from rfl,(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ h₀
  have hn : ‖B‖^2 ≤ 2 := by rwa [sq,← CStarRing.norm_star_mul_self,hb]
  have hl : ‖A Ω‖^2 ≤ 2 * (expect Ω A).re := by
    rw [← hb,mul_apply_eq_comp,expect_star_mul,
      show (⟪B Ω,B Ω⟫_ℂ).re = ‖B Ω‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((star B).le_opNorm _) 2).trans ?_
    rw [mul_pow,norm_star]
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hl (sq_nonneg C),sq_nonneg (expect (Y Ω) A).re]

theorem pair (U : Motion H) (hv : U Ω = Ω) (hm : conjugate U M = M)
    (hY : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1) :
    Square M Ω (Y Ω) (2*‖Y‖) ∧ Square M Ω (U (Y Ω)) (2*‖Y‖) := by
  have he : U.conjStarAlgEquiv Y ∈ M.commutant := by
    have hh : U.conjStarAlgEquiv Y ∈ conjugate U M.commutant :=
      mem_conjugate.mpr (by rw [U.conjStarAlgEquiv.symm_apply_apply]; exact hY)
    rwa [← conjugate_commutant,hm] at hh
  have hy : U.conjStarAlgEquiv Y Ω = U (Y Ω) := by
    change U (Y (U.symm Ω)) = _
    rw [show U.symm Ω = Ω from U.symm_apply_eq.mpr hv.symm]
  refine ⟨square hY hx le_rfl,?_⟩
  rw [← hy]
  exact square he (by rw [hy,U.norm_map,hx]) (by
    refine opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    change ‖U (Y (U.symm z))‖ ≤ _
    rw [U.norm_map]
    simpa using Y.le_opNorm (U.symm z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
