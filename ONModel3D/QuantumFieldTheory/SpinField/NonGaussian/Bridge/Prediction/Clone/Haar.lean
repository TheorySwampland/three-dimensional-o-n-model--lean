module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Balance

/-! The limiting radial coefficients are the moments of independent
unit-circle spins with the indicated squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate

open MeasureTheory StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I : Type} [DecidableEq I] [Fintype I]

def term (q : I → ℝ) (p n : I → ℕ) : C(I → Circle,ℂ) :=
  (↑(∏ i, Real.sqrt (q i) ^ (p i + n i)) : ℂ) •
    complexTest (monomial evaluation p / monomial evaluation n)

theorem term_integral {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) :
    (∫ x, term q p n x ∂XY.product I) = circle q p n := by
  classical
  simp only [term,ContinuousMap.smul_apply,integral_smul,orthogonality,
    div_eq_one, Sector.evaluation_injective.eq_iff,circle]
  by_cases he : p = n
  · subst p
    simp only [ite_true,smul_eq_mul,mul_one,← two_mul, pow_mul,
      Real.sq_sqrt (show 0 ≤ q _ from hq _)]
  simp [he]

omit [DecidableEq I] in
theorem term_zero (q : I → ℝ) (x : I → Circle) : term q 0 0 x = 1 := by
  simp [term]

def amplitude (q : I → ℝ) (x : I → Circle) (i : I) : ℂ := Real.sqrt (q i) * (x i:ℂ)

theorem term_left (q : I → ℝ) (p n : I → ℕ) (x : I → Circle) (i : I) :
    term q (p+single i) n x = amplitude q x i * term q p n x := by
  have ht : (∏ j, Real.sqrt (q j)^((p+single i) j+n j)) =
      Real.sqrt (q i) * (∏ j, Real.sqrt (q j)^(p j+n j)) := by
    simp only [Pi.add_apply,add_right_comm (p _) (single _ _),pow_add,
      Finset.prod_mul_distrib]
    have he : (∏ j, Real.sqrt (q j) ^ (single i j)) = Real.sqrt (q i) := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [single]
      exact fun j _ hj => by simp [single,Pi.single_eq_of_ne hj]
    rw [he]; ring
  rw [term,term,ht,monomial_mul,single,monomial_single,pow_one,
    mul_div_right_comm]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,complexTest_mul]
  simp only [amplitude,complexTest_apply,Complex.ofReal_mul]
  change _ * (_ * (x i:ℂ)) = _
  ring

theorem term_right (q : I → ℝ) (p n : I → ℕ) (x : I → Circle) (i : I) :
    term q p (n+single i) x = conj (amplitude q x i) * term q p n x := by
  have ht : (∏ j, Real.sqrt (q j)^(p j+(n+single i) j)) =
      Real.sqrt (q i) * (∏ j, Real.sqrt (q j)^(p j+n j)) := by
    simp only [Pi.add_apply,← add_assoc,pow_add,Finset.prod_mul_distrib]
    have he : (∏ j, Real.sqrt (q j) ^ (single i j)) = Real.sqrt (q i) := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [single]
      exact fun j _ hj => by simp [single,Pi.single_eq_of_ne hj]
    rw [he]; ring
  rw [term,term,ht,monomial_mul,single,monomial_single,pow_one,
    div_mul_eq_div_div,div_eq_mul_inv _ (evaluation i)]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,complexTest_mul,amplitude,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  have hi : complexTest (evaluation i)⁻¹ x = conj (x i : ℂ) := Circle.coe_inv_eq_conj _
  rw [hi]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
