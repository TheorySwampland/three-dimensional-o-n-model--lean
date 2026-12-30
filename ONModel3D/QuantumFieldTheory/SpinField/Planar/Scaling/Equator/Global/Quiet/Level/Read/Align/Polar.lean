module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Linarith

/-! A strict contraction plus any unitary is a sum of two unitaries.
The half sum is an invertible contraction, so its polar factor belongs
to the same algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align

variable {A : Type*} [CStarAlgebra A]

private theorem polar [PartialOrder A] [StarOrderedRing A] {x : A} (hx : IsUnit x)
    (hn : ‖x‖ ≤ 1) :
    ∃ u : unitary A, ∃ b : selfAdjoint A, ‖b‖ ≤ 1 ∧ (u : A) * b = x := by
  let b := CFC.sqrt (star x * x)
  have hb : IsUnit b := (CFC.isUnit_sqrt_iff _).mpr (hx.star.mul hx)
  have hs : IsSelfAdjoint b := (CFC.sqrt_nonneg _).isSelfAdjoint
  let u := x * (↑hb.unit⁻¹ : A)
  have hu : IsUnit u := hx.mul (hb.unit⁻¹).isUnit
  have he : u * b = x := by
    change x * (↑hb.unit⁻¹ : A) * (hb.unit : A) = _
    rw [mul_assoc,Units.inv_mul, mul_one]
  have h₁ : star u * u = 1 := by
    apply hb.mul_left_cancel
    apply hb.mul_right_cancel
    calc
      b * (star u * u) * b = star (u * b) * (u * b) := by
        simp only [star_mul,hs.star_eq,mul_assoc]
      _ = b * 1 * b := by rw [he,mul_one]; exact (CFC.sqrt_mul_sqrt_self _).symm
  refine ⟨⟨u,hu.mem_unitary_of_star_mul_self h₁⟩,⟨b,hs⟩,?_,he⟩
  change ‖CFC.sqrt (star x * x)‖ ≤ 1
  rw [CFC.norm_sqrt _ (star_mul_self_nonneg x),CStarRing.norm_star_mul_self,← sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact hn

private theorem unitary_midpoint {x : A} (hx : IsUnit x) (hn : ‖x‖ ≤ 1) :
    ∃ v w : unitary A, (v : A) + w = x + x := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨u,b,hb,rfl⟩ := polar hx hn
  let z := selfAdjoint.unitarySelfAddISMul b hb
  have he : (z : A) + (star z : A) = (b : A) + b := by
    rw [show (star z : A) = _ from selfAdjoint.star_coe_unitarySelfAddISMul b hb]
    change (b : A) + Complex.I • CFC.sqrt (1 - b^2 : A) + _ = _
    rw [add_assoc,add_comm _ (_-_), sub_add_cancel]
  exact ⟨u*z,u*star z,by
    rw [Submonoid.coe_mul,Submonoid.coe_mul,← mul_add,Unitary.coe_star,he,mul_add]⟩

theorem strict_split [Nontrivial A] {a : A} (ha : ‖a‖ < 1) (u : unitary A) :
    ∃ v w : unitary A, (v : A) + w = (u : A) + a := by
  have hz : IsUnit ((u : A) + a) := by
    have h : ‖a‖ < ‖(↑(Unitary.toUnits u)⁻¹ : A)‖⁻¹ := by
      change ‖a‖ < ‖(↑u⁻¹ : A)‖⁻¹
      rwa [CStarRing.norm_coe_unitary,inv_one]
    exact ((Unitary.toUnits u).add a h).isUnit
  let x := (2⁻¹ : ℝ) • ((u : A) + a)
  have hx : IsUnit x := by
    rw [show x = _ from Algebra.smul_def (2⁻¹ : ℝ) ((u : A) + a)]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2⁻¹ : ℝ) ≠ 0)).map (algebraMap ℝ A)).mul hz
  have hn : ‖x‖ ≤ 1 := by
    dsimp only [x]
    rw [norm_smul,norm_inv,Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2),inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (norm_add_le _ _).trans (by rw [CStarRing.norm_coe_unitary]; linarith)
  obtain ⟨v,w,he⟩ := unitary_midpoint hx hn
  refine ⟨v,w,he.trans ?_⟩
  dsimp only [x]
  rw [← add_smul,show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align
end
