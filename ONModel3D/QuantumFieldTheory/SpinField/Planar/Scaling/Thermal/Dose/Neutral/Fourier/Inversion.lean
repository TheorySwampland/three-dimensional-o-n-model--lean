module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Mode

/-! Reflection makes all the charged coefficients real. The
tensor product of the two circular basis vectors gives an
explicit inverse transform on invariant real tensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial
open scoped ComplexConjugate

variable {m : ℕ} {c : Spin.Color m → ℝ}

open Critical Critical.Interaction Stress

theorem conjugate (hc : Spin.Invariant c) (q : Fin m → Bool) :
    conj (amplitude c q) = amplitude c q := by
  rw [amplitude,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  have h := (Leg.Insert.colors hc hi).2
  have hl (b : Bool) (j : Fin 2) :
      conj (leg b j) = (Color.coeff ![true,false] j : ℂ) * leg b j := by
    fin_cases j <;> cases b <;> simp [leg,Color.coeff,direction]
  rw [map_mul,Complex.conj_ofReal,product,map_prod]
  simp only [hl,Finset.prod_mul_distrib,← Complex.ofReal_prod,h,Complex.ofReal_one,one_mul]

private theorem dual (i j : Fin 2) :
    ∑ b : Bool, leg b i * conj (leg b j) = if i = j then (2:ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [leg,Complex.I_mul_I]

theorem orthogonal (i j : Spin.Color m) :
    ∑ q : Fin m → Bool, product q i * conj (product q j) =
      if i = j then (2:ℂ)^m else 0 := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun k b => leg b (i k) * conj (leg b (j k)))
  rw [Fintype.piFinset_univ] at h
  simp only [dual,Finset.prod_mul_distrib] at h
  simp only [product,map_prod]
  rw [← h]
  by_cases he : i = j
  · simp [he]
  rw [ite_eq_right he]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem inversion (c : Spin.Color m → ℝ) (i : Spin.Color m) :
    ∑ q, amplitude c q * conj (product q i) = (c i : ℂ) * 2^m := by
  simp only [amplitude,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,orthogonal]
  simp

theorem real (hc : Spin.Invariant c) (q : Fin m → Bool) :
    amplitude c q = ((amplitude c q).re : ℂ) := by
  have hi := congrArg Complex.im (conjugate hc q)
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  rw [Complex.ofReal_im]
  linarith only [hi]

theorem expand (hc : Spin.Invariant c) (i : Spin.Color m) :
    ∑ q, (amplitude c q).re * (product q i).re = c i * 2^m := by
  have h := congrArg Complex.re (inversion c i)
  rw [Complex.re_sum,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] at h
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h
  conv_rhs => rw [real hc q]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
