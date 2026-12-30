module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Binary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Value
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith

/-! A vector produced by an operator in the commutant is a component
of the vacuum state with any sufficiently small positive weight. The
other component is implemented by a positive operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear

open Filter MeasureTheory Set
open Level.Relative
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z Ω : H} {p q s t : ℝ}

open Read.Mix (direction norm_direction expect_smul)
open scoped ComplexOrder

variable {Y : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem direction_read (x : H) (a : H →L[ℂ] H) :
    expect x a = ((‖x‖^2 : ℝ) : ℂ) * expect (direction x) a := by
  by_cases hx : x = 0
  · simp [hx,expect_apply]
  have he := expect_smul ‖x‖ (direction x) a
  rw [direction,smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr hx))] at he
  rwa [Complex.ofReal_pow]

private theorem residual (hY : Y ∈ M.commutant) (h : ‖Y‖^2 ≤ 1) :
    ∃ W ∈ M.commutant, star W * W = 1 - star Y * Y := by
  let D := 1 - star Y * Y
  have hd : 0 ≤ D := by
    rw [show D = 1 - star Y * Y from rfl,sub_nonneg,
      ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg Y),
      CStarRing.norm_star_mul_self,← sq]
    exact h
  have hm : D ∈ M.commutant := sub_mem (one_mem _) (mul_mem (star_mem hY) hY)
  refine ⟨CFC.sqrt D,VonNeumannAlgebra.mem_commutant_iff.mpr (fun a ha => ?_),?_⟩
  · have hc : Commute a D := VonNeumannAlgebra.mem_commutant_iff.mp hm _ ha
    exact (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  · rw [(CFC.sqrt_nonneg D).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self D hd]

private theorem functional (hY : Y ∈ M.commutant) {a : H →L[ℂ] H} (ha : a ∈ M) (Ω : H) :
    expect (Y Ω) a = expect Ω (star Y * Y * a) := by
  rw [mul_assoc,← VonNeumannAlgebra.mem_commutant_iff.mp hY _ ha,expect_star_mul,
    mul_apply_eq_comp,expect_apply]

theorem split_vacuum (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1)
    (hp : 0 < p) (hq : p < 1) (hs : p * ‖Y‖^2 ≤ 1) :
    ∃ y, BinaryMix M p (1-p) (Y Ω) y Ω := by
  let A := ((Real.sqrt p):ℂ) • Y
  have hA : A ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have ha : ‖A‖^2 ≤ 1 := by
    rw [show A = ((Real.sqrt p):ℂ) • Y from rfl,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp.le]
    exact hs
  obtain ⟨W,hW,he⟩ := residual hA ha
  have he' (a : H →L[ℂ] H) (ha : a ∈ M) :
      expect Ω a = (p:ℂ) * expect (Y Ω) a + expect (W Ω) a := by
    have eh : expect (A Ω) a = (p:ℂ) * expect (Y Ω) a := by
      rw [show A Ω = ((Real.sqrt p):ℂ) • Y Ω from rfl,expect_smul,← Complex.ofReal_pow,
        Real.sq_sqrt hp.le]
    rw [← eh,functional hA ha,functional hW ha,← map_add,← add_mul,he,add_sub_cancel,one_mul]
  have hm : ‖W Ω‖ ^ 2 = 1-p := by
    have he := congrArg Complex.re (he' 1 (one_mem M))
    have h₁ (x : H) : (expect x 1).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [Complex.add_re,Complex.re_ofReal_mul,h₁,h₁,h₁,hΩ,hx] at he
    linarith only [he]
  have hn : W Ω ≠ 0 := fun h => by simp [h] at hm; linarith only [hm,hq]
  refine ⟨direction (W Ω),hp,sub_pos.mpr hq,hx,norm_direction hn,hΩ,fun a ha => ?_⟩
  rw [he' a ha,direction_read (W Ω),hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
