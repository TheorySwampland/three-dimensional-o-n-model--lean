module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Word
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing a prepared state with the modular quarter vector gives
a square bound on every positive effect. For the mean of the two
signs the same identity instead uses the centered even vector. -/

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

open UniqueCFT.Modular (Cyclic)
variable {u v : H} {m : ℝ}

open scoped Real
variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

def Pairs (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (x u : H) (m : ℝ) : Prop :=
  ∀ A ∈ M, (m:ℂ) * expect x A = ⟪test h h' A (π/2),u⟫_ℂ

def Even (M : VonNeumannAlgebra H) (Ω x y : H) (ε : ℝ) : Prop :=
  ∀ A ∈ M, ‖A‖ ≤ 1 →
    ‖(2:ℂ)⁻¹ * (expect x A + expect y A) - expect Ω A‖ ≤ ε

theorem vacuum_pair (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hA : Y ∈ M) :
    expect Ω Y = ⟪test h h' Y (π/2),Ω⟫_ℂ := by
  let S := UniqueCFT.Modular.standard h h'
  have h₁ := along_reach (UniqueCFT.Modular.local_graph h h' (star_mem hA))
    (le_refl 0) (half_pos Real.pi_pos) (by linarith only [Real.pi_pos])
  rw [along_zero (UniqueCFT.Modular.local_graph h h' (star_mem hA)),zero_add] at h₁
  have h₂ : Reach (fun t => UniqueCFT.Modular.unitary S t) Ω Ω (π/2) :=
    ⟨fun _ => Ω,differentiableOn_const _,continuousOn_const,⟨_,fun _ _ _ => le_rfl⟩,
      fun t => (UniqueCFT.Modular.unitary_vacuum h h' t).symm,
      fun t => (UniqueCFT.Modular.unitary_vacuum h h' t).symm⟩
  have he := Reach.symmetric (U := fun t => (UniqueCFT.Modular.unitary S t).toLinearIsometry)
    (half_pos Real.pi_pos) h₁ h₂
  rw [expect_apply,← adjoint_inner_left,← star_eq_adjoint]
  exact he.symm

theorem Pairs.square (p : Pairs h h' x u m) (hm : 1 ≤ m) (hu : ‖u‖ ≤ C) :
    Square M Ω x (2*C) := by
  intro A hA h₀ ha
  have hh := norm_inner_le_norm (𝕜 := ℂ) (test h h' A (π/2)) u
  rw [← p A hA,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hm)] at hh
  have hi : |(expect x A).re| ≤ ‖test h h' A (π/2)‖ * C :=
    (Complex.abs_re_le_norm _).trans ((le_mul_of_one_le_left (norm_nonneg _) hm).trans
      (hh.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))))
  have ht := test_norm h h' hA
  rw [h₀.isSelfAdjoint.star_eq,← sq] at ht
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
  linarith only [hs,mul_le_mul_of_nonneg_right ht (sq_nonneg C),
    mul_le_mul_of_nonneg_right hl (sq_nonneg C),mul_nonneg (sq_nonneg ‖A Ω‖) (sq_nonneg C)]

theorem Pairs.even (p : Pairs h h' x u m) (q : Pairs h h' y v m)
    (hΩ : ‖Ω‖ = 1) (hm : 1 ≤ m)
    (he : ‖((2:ℂ)⁻¹) • (u+v) - (m:ℂ) • Ω‖ ≤ ε) :
    Even M Ω x y ε := by
  intro A hA hn
  have hh : ‖test h h' A (π/2)‖ ≤ 1 := by
    have hl := test_norm h h' hA
    have hu : ‖star A Ω‖ ≤ 1 :=
      ((star A).le_of_opNorm_le ((norm_star _).trans_le hn) Ω).trans_eq (by rw [hΩ,one_mul])
    have hv : ‖A Ω‖ ≤ 1 := (A.le_of_opNorm_le hn Ω).trans_eq (by rw [hΩ,one_mul])
    have hs := hl.trans (mul_le_mul hu hv (norm_nonneg _) zero_le_one)
    exact le_of_sq_le_sq (by simpa using hs) zero_le_one
  have hi := (norm_inner_le_norm (𝕜 := ℂ) (test h h' A (π/2)) (((2:ℂ)⁻¹) • (u+v) - (m:ℂ) • Ω)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans he)
  rw [inner_sub_right,inner_smul_right,inner_smul_right,inner_add_right,← p A hA,← q A hA,
    ← vacuum_pair h h' hA,← mul_add,mul_left_comm (2:ℂ)⁻¹,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hm)] at hi
  exact (le_mul_of_one_le_left (norm_nonneg _) hm).trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
