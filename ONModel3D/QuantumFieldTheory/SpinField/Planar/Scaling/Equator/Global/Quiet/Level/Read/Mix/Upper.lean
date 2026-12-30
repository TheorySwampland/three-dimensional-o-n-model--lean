module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Lower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper entropy error of a component depends only on both
vector norms. A tangent bound for the logarithm keeps this error
small when one of the two components is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix

open Real
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {x y u v : H} {m n : ℕ}
    {R : Spectrum A (Fin m)} {S : Spectrum A (Fin n)} {a : ℝ}

private theorem tangent (hr : R.Diagonal x) (S : Spectrum A (Fin n)) (y : H)
    (ha : 0 < a) (i : Fin m) (j : Fin n) :
    R.overlap S x i j * (log (mass S x y j) - log (R.weights x i)) ≤
      R.weights (S.ray j).vector i * (a * mass S x y j) -
        R.overlap S x i j * (1 + log a) := by
  have hw : 0 ≤ R.weights (S.ray j).vector i := (R.ray i).weight_nonneg _
  by_cases h₀ : R.overlap S x i j = 0
  · simp only [h₀,zero_mul,sub_zero]
    exact mul_nonneg hw (mul_nonneg ha.le (mass_nonneg _ _ _ _))
  obtain ⟨hp,hq⟩ := positive hr S y h₀
  have ht := log_le_sub_one_of_pos (div_pos (mul_pos ha hq) hp)
  rw [log_div (mul_pos ha hq).ne' hp.ne',log_mul ha.ne' hq.ne'] at ht
  have he : R.overlap S x i j * (a * mass S x y j / R.weights x i) =
      R.weights (S.ray j).vector i * (a * mass S x y j) := by
    rw [overlap_weight hr S]
    field_simp
  have hm : 0 ≤ R.overlap S x i j := sq_nonneg _
  linarith only [he,mul_le_mul_of_nonneg_left ht hm]

theorem excess_tangent (ha : Factor A) (S : Spectrum A (Fin n)) (x y : H) (hat : 0 < a) :
    excess S x y ≤ a * (‖x‖^2 + ‖y‖^2) - ‖x‖^2 * (1 + log a) := by
  obtain ⟨m,R,hr⟩ := ha.exists_diagonal x
  rw [excess_eq hr S]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    tangent hr S y hat i j).trans_eq ?_
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,overlap_sum hr S]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,weights_sum,Ray.unit,one_pow,one_mul,← Finset.mul_sum,mass_sum]

private theorem tangent_le {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    r/(r+s) * (r^2+s^2) - r^2 * (1 + log (r/(r+s))) ≤ 2*r*s := by
  have hp := add_pos_of_pos_of_nonneg hr hs
  have h₁ : r/(r+s) * (r^2+s^2) ≤ r*(r+s) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hr.le hs]) hr.le
  have h₂ := log_le_sub_one_of_pos (div_pos hp hr)
  have he : log ((r+s)/r) = -log (r/(r+s)) := by rw [← inv_div,log_inv]
  rw [he] at h₂
  have h₃ : r^2 * ((r+s)/r - 1) = r*s := by field_simp; ring
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)]

theorem excess_le (ha : Factor A) (S : Spectrum A (Fin n)) (x y : H) :
    excess S x y ≤ 2*‖x‖*‖y‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx|hx
  · obtain ⟨_,_,h₀⟩ := ha.exists_diagonal (0:H)
    simp [norm_eq_zero.mp hx.symm,excess,h₀.factor_eq,Spectrum.entropy,Spectrum.weights,Ray.weight]
  exact (excess_tangent ha S x y
    (div_pos hx (add_pos_of_pos_of_nonneg hx (norm_nonneg _)))).trans (tangent_le hx (norm_nonneg _))

private theorem pair_eq (S : Spectrum A (Fin n)) (x y : H) :
    excess S x y + excess S y x = factorEntropy x A + factorEntropy y A +
      ∑ j, mass S x y j * log (mass S x y j) := by
  have he : mass S y x = mass S x y := funext fun _ => add_comm _ _
  rw [excess,excess,he]
  simp only [mass,add_mul,Finset.sum_add_distrib]
  ring

/-- Two decompositions of the same state on a finite factor need no
shared basis for their component states. -/
theorem entropy_pair_le (ha : Factor A)
    (he : ∀ a ∈ A, expect x a + expect y a = expect u a + expect v a) :
    factorEntropy x A + factorEntropy y A ≤
      factorEntropy u A + factorEntropy v A + 4*‖x‖*‖y‖ := by
  obtain ⟨n,S,hs⟩ := paired ha x y
  have h₁ := pair_eq S x y
  have h₂ := pair_eq S u v
  rw [mass_eq S he] at h₁
  have h := hs.congr he
  linarith only [h₁,h₂,excess_nonneg ha h,excess_nonneg ha h.symm,
    excess_le ha S x y,excess_le ha S y x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix
end
