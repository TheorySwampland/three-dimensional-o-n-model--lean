module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Vector
import Mathlib.Tactic.Module

/-! Exactly two normalized quarter pairs suffice to express a
real quarter test. Their individual coefficients are unrestricted,
including the case of a zero square preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace ComplexConjugate Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x y z w : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {hi : D ≤ B} {a c : ℝ}


open Cap.Row (self)
open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply)

theorem normalize (hΩ : ‖Ω‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    ∃ x' z' : H, ∃ a : ℝ, Quarter.Pairs u v x' z' 1 ∧ ‖x'‖ = 1 ∧ (a:ℂ) • z' = z := by
  by_cases hx : x = 0
  · subst x
    have he : z = 0 := by
      apply Nest.unique (r := u) (t := v)
      intro Y hY
      rw [← inner_conj_symm,← hp Y hY,expect_apply,inner_zero_left,mul_zero,map_zero,inner_zero_left]
    refine ⟨Ω,Ω,0,fun Y hy => ?_,hΩ,by simp [he]⟩
    rw [Complex.ofReal_one,one_mul]
    exact Quarter.vacuum_pair u v hy
  refine ⟨_,_,‖x‖^2,Origin.scaled hp ‖x‖⁻¹,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hx)]
  rw [Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,smul_inv_smul₀]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))

theorem test (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (X : self B) :
    ∃ (x z : Bool → H) (c : Bool → ℝ), (∀ i, Quarter.Pairs u v (x i) (z i) 1) ∧
      (∀ i, ‖x i‖ = 1) ∧ Signal.total c z = Row.quarter u v X := by
  obtain ⟨Y,_,hY⟩ := Pass.change_side u v (by rwa [VonNeumannAlgebra.commutant_commutant]) X
  obtain ⟨x,z,a,hx,h₁,ha⟩ := normalize hΩ (Gap.pairing u v (add_mem (one_mem _) Y.property.1))
  obtain ⟨y,w,b,hy,h₂,hb⟩ := normalize hΩ (Gap.pairing u v (sub_mem (one_mem _) Y.property.1))
  refine ⟨fun i => if i then x else y,fun i => if i then z else w,
    fun i => if i then a/4 else -(b/4),?_,?_,?_⟩
  · intro j
    cases j
    · exact hy
    exact hx
  · intro j
    cases j
    · exact h₂
    exact h₁
  have hm := Price.squares u v Y
  rw [← ha,← hb] at hm
  change Row.opposite u v Y = _ at hY
  rw [hY] at hm
  simp only [Signal.total,Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_neg]
  refine Eq.trans (b := (4:ℂ)⁻¹ • ((a:ℂ) • z - (b:ℂ) • w)) ?_ ?_
  · module
  rw [hm]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
