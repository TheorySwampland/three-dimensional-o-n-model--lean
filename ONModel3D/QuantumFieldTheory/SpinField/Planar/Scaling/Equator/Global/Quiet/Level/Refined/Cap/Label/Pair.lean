module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compute the two-component reference state in the amplified algebra. -/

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

open UniqueCFT.Entropy.PulseWord.Algebra.Amplification (put put_norm inner_put_left diag diag_put put_apply)
open Corner.Mix (diag_pair)
variable [CompleteSpace H] {M : VonNeumannAlgebra H}

omit [CompleteSpace H] in
theorem add_sq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0) (t : ℝ) :
    ‖x+(t:ℂ) • y‖^2 = 1+t^2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,he,mul_zero,map_zero,
    norm_smul,Complex.norm_real,norm_eq_abs,hx,hy,mul_one,sq_abs]
  ring

omit [CompleteSpace H] in
theorem pair_norm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0) (t : ℝ) :
    ‖pair (x+(t:ℂ) • y) (x-(t:ℂ) • y)‖^2 = 2*(1+t^2) := by
  rw [pair_sq,add_sq hx hy he,show x-(t:ℂ) • y = x+((-t:ℝ):ℂ) • y by
    rw [Complex.ofReal_neg,neg_smul,sub_eq_add_neg],add_sq hx hy he]
  ring

omit [CompleteSpace H] in
theorem direction_sq (x : H) (A : H →L[ℂ] H) :
    ‖A (direction x)‖^2 = ‖A x‖^2 / ‖x‖^2 := by
  rw [direction,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    mul_pow,inv_pow,div_eq_inv_mul]

theorem reference (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0)
    (t : ℝ) (A : Corner.Mix.DoubleSpace H →L[ℂ] Corner.Mix.DoubleSpace H) (hA : A ∈ twice M) :
    ‖star A (direction (pair (x+(t:ℂ) • y) (x-(t:ℂ) • y)))‖^2 =
      (√(1+t^2))⁻¹^2 * ‖star A (copy x)‖^2 +
      (t/√(1+t^2))^2 * ‖star A (copy y)‖^2 := by
  have hr : 0 < 1+t^2 := by positivity
  have hv : star A ∈ twice M := star_mem hA
  obtain ⟨B,hB,hb⟩ := hv
  rw [direction_sq,pair_norm hx hy he,← hb,diag_pair,pair_sq,copy,copy,diag_put,diag_put,
    put_norm,put_norm,map_add,map_sub,map_smul,
    parallelogram_law_with_norm (𝕜 := ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,div_pow,inv_pow,Real.sq_sqrt hr.le]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
