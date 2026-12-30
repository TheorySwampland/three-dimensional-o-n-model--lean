module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Binary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quadratic relative entropy bound from a linear estimate on the
expectation difference. Translate each variational test by the scalar
maximizer for identical states. Its two penalties become squares. -/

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

open UniqueCFT.Entropy

omit [CompleteSpace H] in
private theorem centered_norm (hx : ‖x‖ = 1) (a : H →L[ℂ] H) (hr : 0 < s) :
    ‖(a - (s:ℂ) • 1) x‖ ^ 2 = ‖a x‖ ^ 2 - 2*s*(expect x a).re + s^2 := by
  rw [sub_apply,smul_apply,one_apply_eq_self,norm_sub_sq (𝕜 := ℂ),norm_smul,
    Complex.norm_real,Real.norm_of_nonneg hr.le,hx,mul_one,inner_smul_right]
  change ‖a x‖ ^ 2 - 2*((s:ℂ) * ⟪a x,x⟫_ℂ).re + _ = _
  rw [Complex.re_ofReal_mul,← inner_conj_symm,Complex.conj_re,expect_apply,mul_assoc]

omit [CompleteSpace H] in
private theorem centered_difference (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (a : H →L[ℂ] H) (s : ℝ) :
    (expect x (a - (s:ℂ) • 1)).re - (expect Ω (a - (s:ℂ) • 1)).re =
      (expect x a).re - (expect Ω a).re := by
  have he {u : H} (hu : ‖u‖ = 1) : expect u 1 = 1 := by
    rw [expect_apply,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hu]
    simp
  rw [map_sub,map_sub,map_smul,map_smul,he hx,he hΩ,Complex.sub_re,Complex.sub_re]
  ring

private theorem quadratic_score (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1)
    (h : ∀ a ∈ M, (expect x a).re - (expect Ω a).re ≤ s * ‖star a Ω‖) (ht : 0 < t) :
    integrand (score M (expect x) (expect Ω)) t ≤ (1/(1+t)*s)^2 := by
  let r := 1/(1+t)
  have hr : 0 < r := one_div_pos.mpr (add_pos one_pos ht)
  have he : r * (1+t) = 1 := div_mul_cancel₀ _ (add_pos one_pos ht).ne'
  refine sub_le_iff_le_add.mpr (ciSup_le fun a => ?_)
  let b := a.val - (r:ℂ) • 1
  have hb : b ∈ M := sub_mem a.property (M.toStarSubalgebra.smul_mem (one_mem M) _)
  have hl := h b hb
  rw [show b = a.val - (r:ℂ) • 1 from rfl,centered_difference hx hΩ] at hl
  have h₁ := mul_nonneg ht.le (sq_nonneg ‖b x‖)
  have h₂ : ‖star b Ω‖^2 =
      ‖star a.val Ω‖ ^ 2 - 2*r*(expect Ω a.val).re + r^2 := by
    rw [show b = a.val - (r:ℂ) • 1 from rfl,star_sub,star_smul,star_one,RCLike.star_def,
      Complex.conj_ofReal,centered_norm hΩ _ hr,expect_star,Complex.star_def,Complex.conj_re]
  rw [show b = a.val - (r:ℂ) • 1 from rfl,centered_norm hx _ hr] at h₁
  rw [score_term]
  change 2 * (expect x a.val).re - _ ≤ (r*s)^2 + r
  have h₃ : (expect x a.val).re - (expect Ω a.val).re ≤ s * ‖star b Ω‖ := hl
  linarith only [h₁,h₂,sq_nonneg (r*s-‖star b Ω‖),mul_le_mul_of_nonneg_left h₃ hr.le,
    congrArg (fun u : ℝ => u * r) he,congrArg (fun u : ℝ => u * (expect x a.val).re) he]

private theorem rational (ht : 0 < t) (s : ℝ) :
    (1/(1+t)*s)^2 ≤ 2*s^2*(1/(1/2+t)-1/(1+t)) := by
  rw [mul_pow]
  have he : (1/(1+t))^2 ≤ 2*(1/(1/2+t)-1/(1+t)) := by
    field_simp
    linarith only [ht]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg s)).trans_eq (by ring)

theorem quadratic (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) (hi : FiniteAt M x Ω)
    (h : ∀ a ∈ M, (expect x a).re - (expect Ω a).re ≤ s * ‖star a Ω‖) :
    cost M x Ω ≤ 2*s^2*(-Real.log (1/2)) := by
  have hp : (0:ℝ) < 1/2 := one_half_pos
  have hb := (Kosaki.integrableOn_sub hp).const_mul (2*s^2)
  refine (setIntegral_mono_on hi hb measurableSet_Ioi
    (fun t ht => (quadratic_score hx hΩ h ht).trans (rational ht s))).trans_eq ?_
  rw [integral_const_mul,Kosaki.integral_sub hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
