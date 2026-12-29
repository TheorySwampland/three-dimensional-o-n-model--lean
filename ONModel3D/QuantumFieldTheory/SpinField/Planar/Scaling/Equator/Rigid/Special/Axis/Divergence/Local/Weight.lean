module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Disk
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A rational weight of order n on the upper half-plane. It equals one
at the imaginary unit, stays bounded on the half-plane and pays for n
powers of the distance from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Complex Set
open scoped ComplexConjugate

def weight (n : ℕ) (z : ℂ) : ℂ := ((1 + (n:ℂ)⁻¹) / (1 - I * (n:ℂ)⁻¹ * z))^n

private theorem lower (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    1 ≤ ‖1 - I * (n:ℂ)⁻¹ * z‖ ∧ (n:ℝ)⁻¹ * ‖z‖ ≤ ‖1 - I * (n:ℂ)⁻¹ * z‖ := by
  let e : ℝ := (n:ℝ)⁻¹
  have he : 0 ≤ e := by positivity
  have hn : (n:ℂ)⁻¹ = (e:ℂ) := by simp [e]
  have hr : (1 - I * (n:ℂ)⁻¹ * z).re = 1 + e * z.im := by rw [hn]; simp [mul_re,mul_im]
  have hi : (1 - I * (n:ℂ)⁻¹ * z).im = -(e * z.re) := by rw [hn]; simp [mul_re,mul_im]
  have hs : ‖1 - I * (n:ℂ)⁻¹ * z‖^2 = (1 + e*z.im)^2 + (e*z.re)^2 := by
    rw [← normSq_eq_norm_sq,normSq_apply,hr,hi]
    ring
  have hp : 0 ≤ e * z.im := mul_nonneg he hz
  constructor
  · refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
    rw [hs]
    nlinarith only [hp,sq_nonneg (e*z.re)]
  · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [hs,mul_pow,← normSq_eq_norm_sq,normSq_apply]
    nlinarith only [hp]

theorem weight_denominator (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : 1 - I * (n:ℂ)⁻¹ * z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (lower n hz).1)

theorem weight_one (n : ℕ) : weight n I = 1 := by
  have h : 1 - I * (n:ℂ)⁻¹ * I = 1 + (n:ℂ)⁻¹ := by
    rw [mul_right_comm,I_mul_I]
    ring
  rw [weight,h,div_self,one_pow]
  rw [← h]
  exact weight_denominator n (by simp)

theorem weight_conj (n : ℕ) (y : ℝ) : conj (weight n y) = weight n (-y : ℝ) := by
  simp only [weight,map_pow,map_div₀,map_add,map_sub,map_mul,map_one,map_inv₀,map_natCast,
    conj_I,conj_ofReal,ofReal_neg]
  congr 2
  ring

private theorem numerator (n : ℕ) : (1 + (n:ℝ)⁻¹)^n ≤ Real.exp 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  calc
    _ ≤ (Real.exp (n:ℝ)⁻¹)^n := pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n
    _ = _ := by
      rw [← Real.exp_natCast_mul,mul_inv_cancel₀ (by positivity)]

private theorem weight_norm (n : ℕ) (z : ℂ) :
    ‖weight n z‖ = (1 + (n:ℝ)⁻¹)^n / ‖1 - I * (n:ℂ)⁻¹ * z‖^n := by
  have h : ‖1 + (n:ℂ)⁻¹‖ = 1 + (n:ℝ)⁻¹ := by
    rw [show 1 + (n:ℂ)⁻¹ = ((1 + (n:ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [weight,norm_pow,norm_div,h,div_pow]

theorem weight_bound (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : ‖weight n z‖ ≤ Real.exp 1 := by
  rw [weight_norm]
  refine (div_le_self (by positivity) (one_le_pow₀ (lower n hz).1)).trans (numerator n)

theorem weight_pays (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖weight n z‖ * ‖z‖^n ≤ Real.exp 1 * (n:ℝ)^n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weight]
  have hd : 0 < ‖1 - I * (n:ℂ)⁻¹ * z‖^n :=
    pow_pos (zero_lt_one.trans_le (lower n hz).1) n
  rw [weight_norm,div_mul_eq_mul_div,div_le_iff₀ hd]
  have hp := pow_le_pow_left₀ (by positivity) (lower n hz).2 n
  have hz' : ‖z‖^n = (n:ℝ)^n * ((n:ℝ)⁻¹ * ‖z‖)^n := by
    rw [← mul_pow,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [hz',mul_assoc]
  exact mul_le_mul (numerator n) (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity) (Real.exp_pos 1).le

theorem weight_hol (n : ℕ) : DifferentiableOn ℂ (weight n) {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.pow ?_ n)
  exact (differentiableAt_const _).div (by fun_prop) (weight_denominator n hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The weight makes every function of smaller polynomial growth decay. -/
theorem weighted_decays {G : ℂ → E} {n m : ℕ} {A : ℝ} (hm : m < n)
    (hd : DifferentiableOn ℂ G {z : ℂ | 0 < z.im}) (hc : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ A * (1+‖z‖)^m) :
    Decays fun z => weight n z • G z where
  hol := ((weight_hol n).mono fun z hz => le_of_lt (show 0 < z.im from hz)).smul hd
  cont := (weight_hol n).continuousOn.smul hc
  zero := by
    intro ε hε
    have hA : 0 ≤ A := by
      have := (norm_nonneg _).trans (hb 0 (by simp))
      simpa using this
    let D := Real.exp 1 * (n:ℝ)^n * (A * 2^m)
    have hD : 0 ≤ D := by positivity
    refine ⟨max 1 (D/ε),fun z hz hR => ?_⟩
    have h₁ : 1 ≤ ‖z‖ := (le_max_left _ _).trans hR
    have h₂ : D/ε ≤ ‖z‖ := (le_max_right _ _).trans hR
    have hp : 0 < ‖z‖ := zero_lt_one.trans_le h₁
    have hg : ‖G z‖ ≤ A * 2^m * ‖z‖^m := by
      refine (hb z hz).trans ?_
      rw [mul_assoc,← mul_pow]
      gcongr
      rw [two_mul]
      exact add_le_add h₁ le_rfl
    have hn : ‖z‖^m * ‖z‖ ≤ ‖z‖^n := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h₁ hm
    rw [norm_smul]
    have hw := weight_pays n hz
    have hh : ‖weight n z‖ * ‖G z‖ * ‖z‖ ≤ D := by
      calc
        _ ≤ ‖weight n z‖ * (A * 2^m * ‖z‖^m) * ‖z‖ := by gcongr
        _ = ‖weight n z‖ * (‖z‖^m * ‖z‖) * (A * 2^m) := by ring
        _ ≤ ‖weight n z‖ * ‖z‖^n * (A * 2^m) := by gcongr
        _ ≤ D := by unfold D; gcongr
    have he : D ≤ ε * ‖z‖ := by rwa [div_le_iff₀ hε,mul_comm] at h₂
    exact le_of_mul_le_mul_right (hh.trans he) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
