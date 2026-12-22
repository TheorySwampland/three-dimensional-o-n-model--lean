module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Line
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Moment
import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-!
# The finite-volume Lee–Yang input

Normalize each line restriction at zero. The normalization is eventually
defined because the shifted partition function is positive. The real and
imaginary parts of the resulting derivative limits give, respectively,
the coefficient approximation and vanishing of the odd moments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Filter MeasureTheory MvPolynomial StatisticalMechanics.LeeYang
open scoped Topology

private theorem approximation_of_tendsto {m : ℕ → ℝ} {p : ℕ → Polynomial ℝ}
    (hp : ∀ᶠ j in atTop, (p j).Splits ∧ (p j).eval 0 = 1)
    (ht : ∀ n : ℕ, Tendsto (fun j => (((n.factorial : ℝ) * (p j).coeff n : ℝ) : ℂ))
      atTop (𝓝 ((-Complex.I)^n * (m n : ℂ)))) :
    HasSplitApproximation m := by
  constructor
  · intro k
    have h := (Complex.continuous_im.tendsto _).comp (ht (2*k+1))
    simp only [Function.comp_def, Complex.ofReal_im] at h
    have he := tendsto_nhds_unique h tendsto_const_nhds
    rw [pow_succ, pow_mul, neg_sq, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      zero_add, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im,
      Complex.I_im, zero_mul, add_zero, mul_neg_one, neg_mul, neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero k (by norm_num))
  · refine isClosed_closure.mem_of_tendsto (f := fun j => (p j).coeff)
      (tendsto_pi_nhds.mpr fun n => ?_) (hp.mono fun j hj =>
        subset_closure ⟨p j,hj.1,hj.2,rfl⟩)
    have hr := (Complex.continuous_re.tendsto _).comp (ht n)
    simp only [Function.comp_def, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hr
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simpa only [charCoeff, momentCoeff, ← mul_div_assoc, mul_div_cancel_left₀ _ hn] using
      hr.div_const (n.factorial : ℝ)

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N}
  {H : (I → Spin N) → ℝ} {f : I → ℝ}

/-- For every nonnegative weight profile in the distinguished direction
of an admissible spin model, including the zero profile. -/
theorem approximation_of_admits (ha : Admits a H) (hf : ∀ i, 0 ≤ f i) :
    HasSplitApproximation (fun n => mean H (fun σ => projection f a σ ^ n)) := by
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := ha
  let K := fun σ => H σ + r
  have hpos : (partition K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partition_pos (hc.add_const r)).ne'
  have h0 : Tendsto (fun j => (eval x (P j) : ℂ)) atTop (𝓝 (partition K : ℂ)) := by
    simpa only [integral_complex_ofReal, partition, K] using hr.tendsto
  let p (j : ℕ) := Polynomial.C (eval x (P j))⁻¹ * affineLineRestriction x (beam f a) (P j)
  apply approximation_of_tendsto (p := p)
  · filter_upwards [eventually_gt_atTop 0, h0.eventually_ne hpos] with j hj hn
    refine ⟨(splits_beam hs hf x hj).C_mul _,?_⟩
    unfold p
    rw [Polynomial.eval_mul, Polynomial.eval_C, line_zero,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mp hn)]
  intro n
  rw [← mean_add_const H _ r, mean, Complex.ofReal_div, ← mul_div_assoc]
  refine ((tendsto_line hr f n).div h0 hpos).congr fun j => ?_
  unfold p
  rw [Polynomial.coeff_C_mul, mul_left_comm, coeff_line, Complex.ofReal_mul,
    Complex.ofReal_inv, div_eq_inv_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
