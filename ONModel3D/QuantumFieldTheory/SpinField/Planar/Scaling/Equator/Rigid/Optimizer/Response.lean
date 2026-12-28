module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Before scalar optimization, retain both distorted norms. The
diameter variation is purely imaginary. The arc variation has a real
cross term, whose sign comes from the reversed frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Real MeasureTheory Set Polynomial
open Half (remainder remainder_eq remainder_continuous)

def lowerExcess (F : ℝ → ℝ) (s c b : ℝ) (p v : ℝ[X]) (M t u : ℝ) :=
  diameterNorm F s c u * exp (2 * basePart b p u) * (1 + t^2 * M^2 * v.eval u ^ 2) - 1

def upperExcess (F P : ℝ → ℝ) (s c b : ℝ) (p q v : ℝ[X]) (M t r : ℝ) :=
  arcNorm F s c r * exp (2 * arcPart b p q r) *
    (1 + 2 * t * cross P s c v r + t^2*M^2*charge v r) - 1

def expense (F P : ℝ → ℝ) (s c b : ℝ) (p q v : ℝ[X]) (M t : ℝ) :=
  totalCost (lowerExcess F s c b p v M t) (upperExcess F P s c b p q v M t)

variable {F P : ℝ → ℝ} {p q v k : ℝ[X]} {s c b M t ε L : ℝ}

private theorem poly_smooth (p : ℝ[X]) : ContDiff ℝ 2 (fun u : ℝ => p.eval u) := by
  simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) 2

theorem lowerExcess_integrable (h : Density F) (h₂ : ContDiff ℝ 2 F) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hv : v.coeff 0 = 0) (s b : ℝ) (p : ℝ[X]) (M t : ℝ) :
    IntegrableOn (folded (lowerExcess F s c b p v M t)) (Ioo 0 1) := by
  let f := lowerExcess F s c b p v M t
  have h₀ : f 0 = 0 := by
    have h₁ : v.eval 0 = 0 := (coeff_zero_eq_eval_zero v).symm.trans hv
    simp [f, lowerExcess, basePart, h₁]
  have hd : ContDiffAt ℝ 2 f 0 := by
    have h₁ := diameter_norm_smooth h₂ hc s
    have hp := poly_smooth p
    have hv' := poly_smooth v
    unfold f lowerExcess basePart
    fun_prop
  have hf : ContinuousOn f (Icc (-1) 1) := by
    have h₁ := diameter_norm_continuous h hc s
    have hp := p.continuous
    have hv' := v.continuous
    unfold f lowerExcess basePart
    fun_prop
  apply integrable_folded (b := deriv f 0) (remainder_continuous hf hd)
  intro u
  change f u = _
  rw [remainder_eq, h₀]
  ring

theorem upperExcess_integrable (h : Density F) (hs : Band P) (hv : Represents k v)
    (s c b : ℝ) (p q : ℝ[X]) (M t : ℝ) :
    IntegrableOn (upperExcess F P s c b p q v M t) (Ioo 0 1) := by
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (charge v) (Ioo 0 1) :=
    (charge_continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hu : Continuous (arcPart b p q) :=
    Complex.continuous_re.comp ((model_diff 0 b p q).continuous.comp
      (Complex.continuous_conj.comp continuous_rim))
  have hc : ContinuousOn (fun r => arcNorm F s c r * exp (2 * arcPart b p q r)) (Icc 0 1) :=
    (arc_norm_continuous h c s).mul ((continuous_const.mul hu).rexp.continuousOn)
  have hm := (hi.add ((hs.cross_integrable hv s c).const_mul (2 * t))).add
    (hj.const_mul (t^2 * M^2))
  exact (IntegrableOn.continuousOn_mul_of_subset hc hm isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self).sub hi

private theorem exp_loss (x : ℝ) : exp x - 1 ≤ exp x * x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, exp_zero] at h
  linarith only [h]

theorem lower_estimate (hv : Uniform v L) (he : 0 < ε)
    (hB : ∀ u ∈ Icc (-1 : ℝ) 1, diameterNorm F s c u * exp (2 * basePart b p u) ≤
      exp (6 * ε * u^2)) (M t : ℝ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    lowerExcess F s c b p v M t u ≤
      exp (12 * ε) * (6 * ε + t^2 * M^2 * L) * u^2 := by
  have h₀ := hv.1
  have hu' := pow_le_one₀ (n := 2) (abs_nonneg _) (abs_le.mpr hu)
  rw [sq_abs] at hu'
  have h₁ : exp (6 * ε * u^2) ≤ exp (12 * ε) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_of_le_one_right he.le hu', he])
  have h₂ := mul_le_mul (hB u hu)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv.2.1 u hu)
      (by positivity : 0 ≤ t^2 * M^2))) (by positivity : 0 ≤ 1 + t^2 * M^2 * v.eval u ^ 2)
      (exp_pos _).le
  rw [lowerExcess]
  apply (sub_le_sub h₂ (le_refl (1 : ℝ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 6 * ε + t^2 * M^2 * L)) (sq_nonneg u))
  linarith only [exp_loss (6 * ε * u^2)]

theorem upper_estimate (hv : Uniform v L) (hP : ∀ x, |P x| ≤ M)
    (hB : ∀ r ∈ Icc (0 : ℝ) 1, arcNorm F s c r * exp (2 * arcPart b p q r) ≤ exp (12 * ε))
    (t : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    upperExcess F P s c b p q v M t r ≤
      exp (12 * ε) * (1 + 2*t*cross P s c v r + t^2*M^2*L) - 1 :=
  sub_le_sub (mul_le_mul (hB r hr) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hv.2.2 r hr) (by positivity)))
    (price_nonneg hP s c t v r) (exp_pos _).le) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
