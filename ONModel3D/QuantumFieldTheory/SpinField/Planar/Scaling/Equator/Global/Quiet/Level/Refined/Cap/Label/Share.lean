module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A coherent pair carries at most twice the binary entropy of its two orthogonal components, with their original mass. -/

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

def binary (t : ℝ) := (1+t^2)*log (1+t^2) - t^2*log (t^2)

theorem portion (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0) (ht : t ≠ 0) :
    share M (x+(t:ℂ) • y) (x-(t:ℂ) • y) ≤ binary t := by
  have h₁ : 0 < 1+t^2 := by positivity
  have h₂ := sq_pos_of_ne_zero ht
  let d := √(1+t^2)
  have hd : 0 < d := sqrt_pos.mpr h₁
  have hz : ‖copy (x+(t:ℂ) • y)‖ = d := by
    rw [copy,put_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) hd.le).mp ((add_sq hx hy he t).trans (sq_sqrt h₁.le).symm)
  have hn := norm_pos_iff.mp (hz.symm ▸ hd : 0 < ‖copy (x+(t:ℂ) • y)‖)
  have hu : ⟪copy x,copy y⟫_ℂ = 0 := by
    rw [copy,copy,inner_put_left,put_apply,ite_eq_left rfl,he]
  have hv : direction (copy (x+(t:ℂ) • y)) =
      ((d⁻¹:ℝ):ℂ) • copy x + (((t/d):ℝ):ℂ) • copy y := by
    rw [direction,hz,copy,map_add,map_smul,smul_add,smul_smul,Complex.ofReal_inv,
      Complex.ofReal_div,div_eq_inv_mul]
  have ha : d⁻¹^2+t^2/d^2 = 1 := by
    rw [inv_pow,show d^2 = 1+t^2 from sq_sqrt h₁.le]
    field_simp
  have hsum : d⁻¹^2+(t/d)^2 = 1 := by rwa [div_pow]
  have hi := bound (x := copy x) (y := copy y) ((put_norm ..).trans hx)
    ((put_norm ..).trans hy) hu (norm_direction hn) hv
    (by positivity) (by positivity) hsum (reference hx hy he t)
    ((Corner.Mix.share_admissible M _ _).finite hn)
  rw [share,Corner.Mix.reading,hz]
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg d)).trans_eq ?_
  rw [div_pow,inv_pow,show d^2 = 1+t^2 from sq_sqrt h₁.le,log_inv,log_div h₂.ne' h₁.ne',binary]
  field_simp
  ring

theorem label_le (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0) (ht : t ≠ 0) :
    label M (x+(t:ℂ) • y) (x-(t:ℂ) • y) ≤ 2*binary t := by
  have h := portion (M := M) hx hy he (neg_ne_zero.mpr ht)
  rw [Complex.ofReal_neg,neg_smul,← sub_eq_add_neg,sub_neg_eq_add,
    show binary (-t) = binary t by simp [binary]] at h
  rw [label,two_mul]
  exact add_le_add (portion hx hy he ht) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
