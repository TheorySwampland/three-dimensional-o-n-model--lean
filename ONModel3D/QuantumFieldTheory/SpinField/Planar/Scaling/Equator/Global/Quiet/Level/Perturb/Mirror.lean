module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Twist
public import UniqueCFT.Entropy.WordRay
public import UniqueCFT.Entropy.FiniteChain.Score
public import UniqueCFT.Conformal.Modular.Generation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The perturbed vector is fixed by the modular conjugation. Hence its
state on the algebra dominates a multiple of the old state, and a vector
with finite entropy relative to the old state has finite entropy relative
to the perturbed one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand scaledReference scaledReference_integral)
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω ξ ζ : E}

namespace Relative

/-- Finite relative entropy passes to a dominating reference vector. -/
theorem integrable_of_dominated {c : ℝ} (hc : 0 < c) (hd : ∀ X ∈ M, ‖X Ω‖ ≤ c * ‖X ξ‖)
    (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1)
    (hi : IntegrableOn (integrand (score M (expect ζ) (expect Ω))) (Ioi 0)) :
    IntegrableOn (integrand (score M (expect ζ) (expect ξ))) (Ioi 0) := by
  let a := (c^2)⁻¹
  have ha : 0 < a := by positivity
  have hs := (scaledReference_integral hi ha).1
  refine hs.mono' (measurable M ζ ξ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hta : 0 < t/a := div_pos ht ha
  rw [Real.norm_of_nonneg (integrand_nonneg M hζ hξ ht)]
  refine sub_le_sub_right (ciSup_le fun X => ?_) _
  let Y : ↥M := ⟨(a:ℂ) • X.val,M.toStarSubalgebra.smul_mem X.property _⟩
  have hb := le_ciSup (bounded M ζ Ω hta) Y
  rw [score_term] at hb ⊢
  have h₁ : ⟪ζ, Y.val ζ⟫_ℂ = a * ⟪ζ, X.val ζ⟫_ℂ := by
    change ⟪ζ, (a:ℂ) • X.val ζ⟫_ℂ = _
    rw [inner_smul_right]
  have h₂ : ‖Y.val ζ‖ = a * ‖X.val ζ‖ := by
    change ‖(a:ℂ) • X.val ζ‖ = _
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
  have h₃ : ‖star Y.val Ω‖ = a * ‖star X.val Ω‖ := by
    change ‖star ((a:ℂ) • X.val) Ω‖ = _
    rw [star_smul, RCLike.star_def, conj_ofReal, smul_apply, norm_smul, norm_real,
      Real.norm_of_nonneg ha.le]
  rw [h₁, h₂, h₃, re_ofReal_mul] at hb
  have h₄ : a * ‖star X.val Ω‖ ^ 2 ≤ ‖star X.val ξ‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) (hd _ (star_mem X.property)) 2
    dsimp only [a]
    rw [inv_mul_le_iff₀ (by positivity)]
    rwa [mul_pow] at hp
  change _ ≤ a⁻¹ * score M (expect ζ) (expect Ω) (t/a)
  rw [le_inv_mul_iff₀ ha]
  refine le_trans ?_ hb
  have h₅ := mul_le_mul_of_nonneg_left h₄ ha.le
  have h₆ : t/a * (a * ‖X.val ζ‖) ^ 2 = a * (t * ‖X.val ζ‖ ^ 2) := by
    field_simp
  rw [h₆]
  linarith only [h₅]

end Relative

namespace Perturb.Twist

variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {V A W : ℂ → E →L[ℂ] E}
    (T : Twist h h' V A W)

include T

private theorem orbit_shift (c : ℂ) : Orbit h h' fun z => W z * A (z + c) where
  entire := T.back_entire.mul (T.entire.comp (by fun_prop))
  mem z := mul_mem (T.back_mem z) (T.mem _)
  move s z := by
    rw [T.back_shift, add_right_comm, T.shift s, mul_assoc, ← mul_assoc (W s), T.left, one_mul,
      map_mul]

/-- The perturbed vector is a value of the reflected cocycle, which
belongs to the commutant. -/
theorem mirror : (modularConjugation (standard h h')).push (A (Real.pi * I)) Ω =
    A (Real.pi * I) Ω := by
  have hh := half_push (T.orbit_shift (Real.pi * I)).adjoint
  have hc : conj ((Real.pi:ℂ) * I) = -(Real.pi * I) := by
    rw [map_mul, conj_ofReal, conj_I, mul_neg]
  rw [hc, neg_add_cancel, T.zero, mul_one, map_zero, zero_add, T.back_zero, one_mul, star_star,
    ← hc, T.star_back] at hh
  exact hh.symm

theorem conjugate_fixed :
    (modularConjugation (standard h h')).act (A (Real.pi * I) Ω) = A (Real.pi * I) Ω := by
  conv_rhs => rw [← T.mirror]
  rw [Conjugation.push_apply, modularConjugation_vacuum h h']

/-- The old state is dominated by the perturbed state. -/
theorem dominated : ∃ c : ℝ, 0 < c ∧ ∀ X ∈ M, ‖X Ω‖ ≤ c * ‖X (A (Real.pi * I) Ω)‖ := by
  let J := modularConjugation (standard h h')
  let w := J.push (W (Real.pi * I))
  have hw : w ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact J.push_mem_image (T.back_mem _)
  have h₁ : w (A (Real.pi * I) Ω) = Ω := by
    rw [← T.mirror]
    change (J.push (W (Real.pi * I)) * J.push (A (Real.pi * I))) Ω = Ω
    rw [← J.push_mul, T.left, J.push_one, one_apply_eq_self]
  refine ⟨‖w‖+1,by positivity,fun X hX => ?_⟩
  have h₂ : X Ω = w (X (A (Real.pi * I) Ω)) := by
    conv_lhs => rw [← h₁]
    exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hw X hX) _
  rw [h₂]
  exact (w.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))

end Perturb.Twist
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
