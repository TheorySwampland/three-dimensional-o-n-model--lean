module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A two-coordinate Bessel estimate controls the variational score for splitting a coherent perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label


open Filter MeasureTheory Set Real
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Corner.Linear (cost FiniteAt)
open Corner.Mix (Admissible Together reading label share twice copy pair pair_sq)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w Ω : H} {p q a b s t : ℝ}

theorem bessel (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0) (w : H) :
    (⟪x,w⟫_ℂ).re^2 + (⟪y,w⟫_ℂ).re^2 ≤ ‖w‖^2 := by
  let u := (⟪x,w⟫_ℂ).re
  let v := (⟪y,w⟫_ℂ).re
  have h := sq_nonneg ‖w - (u:ℂ) • x - (v:ℂ) • y‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),
    inner_smul_right,inner_smul_right,inner_sub_left,inner_smul_left,he,
    mul_zero,sub_zero,norm_smul,norm_smul,hx,hy,mul_one,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at h
  simp only [show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl,Complex.re_ofReal_mul,u,v] at h
  have h₁ : (⟪w,x⟫_ℂ).re = (⟪x,w⟫_ℂ).re := by rw [← inner_conj_symm,Complex.conj_re]
  have h₂ : (⟪w,y⟫_ℂ).re = (⟪y,w⟫_ℂ).re := by rw [← inner_conj_symm,Complex.conj_re]
  rw [h₁,h₂] at h
  linarith only [h]

theorem penalty [CompleteSpace H] (hz : ‖z‖ = 1) (A : H →L[ℂ] H) (x : H) :
    (⟪x,A z⟫_ℂ).re^2 ≤ ‖star A x‖^2 := by
  rw [ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.adjoint_inner_left]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm ..).trans_eq (by rw [hz,mul_one]))) _

private theorem scalar (ht : 0 < t) (a p : ℝ) :
    2*(a*p) - (t*p^2+a^2*p^2) ≤ a^2 * (1/(a^2+t)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg ((a^2+t)*p-a)]

theorem estimate [CompleteSpace H] (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0)
    (hz : ‖z‖ = 1) (h : z = (a:ℂ) • x + (b:ℂ) • y)
    (A : H →L[ℂ] H) (ht : 0 < t)
    (hh : ‖star A Ω‖^2 = a^2*‖star A x‖^2 + b^2*‖star A y‖^2) :
    2*(⟪z,A z⟫_ℂ).re - (t*‖A z‖^2 + ‖star A Ω‖^2) ≤
      a^2*(1/(a^2+t)) + b^2*(1/(b^2+t)) := by
  have hf : (⟪z,A z⟫_ℂ).re = a*(⟪x,A z⟫_ℂ).re + b*(⟪y,A z⟫_ℂ).re := by
    refine (congrArg (fun u => (⟪u,A z⟫_ℂ).re) h).trans ?_
    rw [inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [hf,hh]
  linarith only [scalar ht a (⟪x,A z⟫_ℂ).re,scalar ht b (⟪y,A z⟫_ℂ).re,
    mul_le_mul_of_nonneg_left (penalty hz A x) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (penalty hz A y) (sq_nonneg b),
    mul_le_mul_of_nonneg_left (bessel hx hy he (A z)) ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
