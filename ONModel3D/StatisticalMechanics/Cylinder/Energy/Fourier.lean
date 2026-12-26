module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Alias
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Coefficient
import Mathlib.Tactic.Positivity

/-! Fourier extraction of an absolutely convergent complex series.
The normalization is the same as in the translation projectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Copy Finset

variable {L : ℕ+}

theorem coeff_sum {ι : Type*} (k : Square L) {f : ι → Square L → ℂ} {g : Square L → ℂ}
    (h : ∀ y, HasSum (fun i => f i y) (g y)) :
    HasSum (fun i => coeff k (f i)) (coeff k g) :=
  (hasSum_sum (s := univ) fun y _ => (h y).mul_left (phase k (-y))).mul_left _

theorem coeff_tsum {ι : Type*} (k : Square L) {f : ι → Square L → ℂ}
    (h : ∀ y, Summable (fun i => f i y)) :
    coeff k (fun y => ∑' i, f i y) = ∑' i, coeff k (f i) :=
  (coeff_sum k (f := f) (fun y => (h y).hasSum)).tsum_eq.symm

theorem coeff_phase (k j : Square L) (c : ℂ) :
    coeff k (fun y => c * phase j y) = if j = k then c else 0 := by
  unfold coeff
  simp_rw [mul_left_comm (phase k _) c, ← mul_sum]
  rw [sum_phase_mul, mul_left_comm]
  by_cases h : j = k
  · rw [ite_eq_left h, ite_eq_left h.symm, inv_mul_cancel₀ (square_ne_zero L), mul_one]
  rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

theorem coeff_lt (k : Square L) {f : Square L → ℂ} {ε : ℝ} (h : ∀ y, ‖f y‖ < ε) :
    ‖coeff k f‖ < ε := by
  have hp : 0 < (Fintype.card (Square L) : ℝ) := by positivity
  rw [coeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hp]
  refine (norm_sum_le _ _).trans_lt ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul,norm_mul,phase_norm,one_mul] using
    sum_lt_sum_of_nonempty univ_nonempty (fun y _ => h y)

theorem coeff_mul (k : Square L) (c : ℂ) (f : Square L → ℂ) :
    coeff k (fun y => c * f y) = c * coeff k f := by
  unfold coeff
  simp_rw [mul_left_comm (phase k _) c, ← mul_sum]
  exact mul_left_comm _ _ _

theorem coeff_dist (k : Square L) {f g : Square L → ℂ} {ε : ℝ}
    (h : ∀ y, ‖f y - g y‖ < ε) : ‖coeff k f - coeff k g‖ < ε := by
  have hh := coeff_lt k (f := fun y => f y - g y) h
  simpa only [coeff, mul_sub, sum_sub_distrib] using hh

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
