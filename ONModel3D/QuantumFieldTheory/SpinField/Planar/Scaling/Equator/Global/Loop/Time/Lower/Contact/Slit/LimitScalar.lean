module

public import UniqueCFT.Entropy.WordMutual
import Mathlib.Tactic.Linarith

/-! The resolvent at a scalar algebra equals its product-state value. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set MeasureTheory UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Kosaki
open scoped TensorProduct InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

private theorem scalar_trial (hΩ : ‖Ω‖ = 1)
    (hB : ∀ b ∈ B, ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (u : Trial A B) {t : ℝ} (ht : 0 < t) : u.objective Ω t ≤ 1/(1+t) := by
  choose c hc using fun i => hB _ (u.mem_right i)
  let T : H →L[ℂ] H := ∑ i, c i • u.left i
  have hj : u.joint Ω = T Ω := by
    simp only [Trial.joint,T,sum_apply,hc,smul_apply,one_apply_eq_self,map_smul]
  have href : u.reference Ω = (star T) Ω ⊗ₜ[ℂ] Ω := by
    simp only [Trial.reference,T,star_sum,star_smul,hc,star_one,smul_apply,one_apply_eq_self,
      sum_apply,TensorProduct.sum_tmul,TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  let x := (inner ℂ Ω (T Ω)).re
  have hstar : (inner ℂ Ω ((star T) Ω)).re = x := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (T Ω) Ω).symm
  have hx : |x| ≤ ‖T Ω‖ :=
    (Complex.abs_re_le_norm _).trans (by simpa only [hΩ,one_mul] using norm_inner_le_norm Ω (T Ω))
  have hy : |x| ≤ ‖(star T) Ω‖ := by
    rw [← hstar]
    exact (Complex.abs_re_le_norm _).trans (by
      simpa only [hΩ,one_mul] using norm_inner_le_norm Ω ((star T) Ω))
  have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg x) hy 2
  rw [sq_abs] at hx' hy'
  have hs : 2*x-(t*x^2+x^2) ≤ 1/(1+t) := by
    apply (le_div_iff₀ (by linarith only [ht] : 0 < 1+t)).mpr
    nlinarith only [sq_nonneg (1-(1+t)*x)]
  unfold Trial.objective
  rw [hj,href,TensorProduct.norm_tmul,hΩ,mul_one]
  exact (sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left hx' ht.le) hy') _).trans hs

theorem mutual_scalar (hΩ : ‖Ω‖ = 1)
    (hB : ∀ b ∈ B, ∃ c : ℂ, b = c • (1 : H →L[ℂ] H)) :
    mutualInfo Ω A B = 0 := by
  have hres (t : ℝ) (ht : 0 < t) : resolvent Ω A B t = 1/(1+t) :=
    le_antisymm (ciSup_le fun u => scalar_trial hΩ hB u ht) (resolvent_lower hΩ A B ht)
  rw [mutualInfo]
  refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
  intro t ht
  rw [integrand,hres t ht,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
