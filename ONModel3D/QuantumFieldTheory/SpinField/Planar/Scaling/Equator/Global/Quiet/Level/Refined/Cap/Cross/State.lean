module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Centering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Restriction
import Mathlib.Tactic.Ring

/-! Quarter coefficients for a magnetic source plus a complex multiple of the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross


open UniqueCFT.Modular
open Quarter (Pairs test)
open scoped Real ComplexConjugate InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z a : H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {A : H →L[ℂ] H}

open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply)

def Matches (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H) (x : H) :=
  ∃ a ∈ K, Pairs u v x a 1

def Fixed (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H) (w : H) :=
  ∀ x a, Pairs u v x a 1 → ‖x‖ = 1 → a ∈ K → ⟪w,a⟫_ℂ = 0

def Leg (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (x a : H) :=
  ∀ A ∈ B, ⟪test u v A (π/2),a⟫_ℂ = ⟪Ω,A x⟫_ℂ

theorem Leg.dual (h : Leg u v x a) (hA : A ∈ B) :
    ⟪test u v A (π/2),polar (standard u v) a⟫_ℂ = ⟪x,A Ω⟫_ℂ := by
  have he : ⟪polar (standard u v) (polar (standard u v) (test u v A (π/2))),
      polar (standard u v) a⟫_ℂ = ⟪a,polar (standard u v) (test u v A (π/2))⟫_ℂ :=
    conjugation_inner _ _ _
  rw [polar_twice,← star_test u v hA] at he
  rw [he,← inner_conj_symm,h _ (star_mem hA),inner_conj_symm,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

theorem perturb (h : Leg u v x a) (hp : Pairs u v x z 1) (r : ℂ) :
    Pairs u v (Ω + r • x)
      (Ω + r • a + (starRingEnd ℂ) r • polar (standard u v) a +
        ((starRingEnd ℂ) r * r) • z) 1 := by
  intro A hA
  have ht := hp A hA
  rw [Complex.ofReal_one,one_mul,expect_apply] at ht
  have h₁ := Quarter.vacuum_pair u v hA
  rw [expect_apply] at h₁
  simp only [Complex.ofReal_one,one_mul,expect_apply,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,← h₁,← ht,h _ hA,h.dual hA]
  ring

theorem Fixed.all {w : H} (hf : Fixed u v K w) (hp : Pairs u v x z 1) (hz : z ∈ K) :
    ⟪w,z⟫_ℂ = 0 := by
  by_cases hx : x = 0
  · subst x
    have he : z = 0 := by
      apply Nest.unique (r := u) (t := v)
      intro A hA
      rw [← inner_conj_symm,← hp A hA,expect_apply,inner_zero_left,mul_zero,map_zero,inner_zero_left]
    rw [he,inner_zero_right]
  have hn := norm_pos_iff.mpr hx
  have hm := hp.normalize hn
  have hh : Pairs u v (((‖x‖⁻¹:ℝ):ℂ) • x) (((‖x‖^2:ℝ):ℂ)⁻¹ • z) 1 := by
    intro A hA
    rw [Complex.ofReal_one,one_mul,inner_smul_right,← hm A hA,inv_mul_cancel_left₀]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hn.ne')
  have hl := hf _ _ hh (by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hn).le,
    inv_mul_cancel₀ hn.ne']) (K.smul_mem _ hz)
  rw [inner_smul_right] at hl
  exact (mul_eq_zero.mp hl).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hn.ne')))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross
end
