module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Charge

/-! Read projection powers by a binomial expansion. The even power has one balanced sector and the odd power with a specified outer leg has its adjacent sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

theorem expand (z y : ℂ) (n : ℕ) :
    (2:ℝ)^n * (z.re^n * y.re) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (z^k * (conj z^(n-k) * y)).re := by
  have he : z + conj z = ((2*z.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  calc
    _ = ((z + conj z)^n * y).re := by
      rw [he,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_pow]
      ring
    _ = _ := by
      rw [add_pow,Finset.sum_mul,Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm _ (↑(n.choose k):ℂ),mul_assoc,mul_assoc]
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

theorem binomial (w q : I → ℝ) (n : ℕ) (p : I → ℕ) :
    (2:ℝ)^n * mean (LY.energy g q) (fun σ =>
      projection (profile w q) 0 σ ^ n * atom q p 0 σ) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * chosen g w q k (n-k) p := by
  have he : (fun σ => (2:ℝ)^n * (projection (profile w q) 0 σ ^ n * atom q p 0 σ)) =
      fun σ => ∑ k ∈ Finset.range (n+1),
        (n.choose k : ℝ) * component w q k (n-k) p σ := by
    funext σ
    rw [← planar_re]
    exact expand _ _ _
  have hm (c : ℝ) (F : (I → Spin 2) → ℝ) : c * mean (LY.energy g q) F =
      mean (LY.energy g q) (fun σ => c * F σ) := by
    simp only [mean,mul_assoc,integral_const_mul,mul_div_assoc]
  rw [hm,he,linear_sum _ (LY.admits _ _).1 _ _ (F := fun k => component w q k (n-k) p)
    (fun _ => continuous_component ..)]
  simp_rw [component_mean]

theorem only_sector (w q : I → ℝ) (k : ℕ) (p : I → ℕ) (l : ℕ) (hl : l = k + ∑ i, p i) :
    (2:ℝ)^(k+l) * mean (LY.energy g q) (fun σ =>
      projection (profile w q) 0 σ ^ (k+l) * atom q p 0 σ) =
      ((k+l).choose k:ℝ) * chosen g w q k l p := by
  rw [binomial,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left]
  intro m hm hn
  rw [off _ _ _ (by have := Finset.mem_range.mp hm; omega),mul_zero]

theorem even (w q : I → ℝ) (k : ℕ) :
    (2:ℝ)^(2*k) * mean (LY.energy g q) (fun σ => projection (profile w q) 0 σ ^ (2*k)) =
      ((2*k).choose k:ℝ) * raw g w k q := by
  simpa only [two_mul,atom,Clone.term_zero,Complex.one_re,mul_one,chosen,add_zero,raw] using
    only_sector g w q k 0 k (by simp)

theorem atom_single (q : I → ℝ) (a : I) (σ : I → Spin 2) :
    atom q (Pi.single a 1) 0 σ = projection (profile (Pi.single a 1) q) 0 σ := by
  rw [← planar_re,planar,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · have he := Clone.term_left q 0 0 (XY.points I σ) a
    simp only [zero_add,Clone.term_zero,mul_one,Clone.single] at he
    rw [atom,he,Pi.single_eq_same,Complex.ofReal_one,one_mul]
  exact fun b _ h => by rw [Pi.single_eq_of_ne h,Complex.ofReal_zero,zero_mul]

theorem odd (w q : I → ℝ) (k : ℕ) (a : I) :
    (2:ℝ)^(2*k+1) * mean (LY.energy g q) (fun σ =>
      projection (profile w q) 0 σ ^ (2*k+1) * projection (profile (Pi.single a 1) q) 0 σ) =
      ((2*k+1).choose k:ℝ) * carry g w k a q := by
  have he := only_sector g w q k (Pi.single a 1) (k+1) (congrArg (k + ·) (Occupation.sum_unit a).symm)
  simpa only [two_mul,add_assoc,atom_single,chosen,carry] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
