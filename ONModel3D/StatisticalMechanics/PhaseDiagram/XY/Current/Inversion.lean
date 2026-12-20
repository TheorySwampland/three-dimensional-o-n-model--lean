module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Factorial

/-! Point probabilities from mixed falling factorial moments. The inversion
series at each fixed count has finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

open scoped Classical

def inverseFactor (k n : ℕ) : ℝ :=
  (-1 : ℝ)^n / ((k.factorial : ℝ) * n.factorial)

theorem inverseFactor_apply (m k n : ℕ) :
    inverseFactor k n * (m.descFactorial (k+n) : ℝ) =
      (m.choose k : ℝ) * ((-1:ℝ)^n * (m-k).choose n) := by
  have h : (m-k).descFactorial n * m.descFactorial k = m.descFactorial (k+n) := by
    simpa only [Nat.add_sub_cancel_left] using Nat.descFactorial_mul_descFactorial
      (n := m) (Nat.le_add_right k n)
  rw [← h,Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    inverseFactor]
  push_cast
  field_simp

theorem hasSum_inverseFactor (m k : ℕ) :
    HasSum (fun n => inverseFactor k n * (m.descFactorial (k+n) : ℝ))
      (if m = k then (1 : ℝ) else 0) := by
  have h (n : ℕ) (hn : n ∉ Finset.range (m-k+1)) :
      inverseFactor k n * (m.descFactorial (k+n) : ℝ) = 0 := by
    rw [Finset.mem_range] at hn
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero]
  have he : ∑ n ∈ Finset.range (m-k+1), inverseFactor k n * (m.descFactorial (k+n) : ℝ) =
      if m = k then (1 : ℝ) else 0 := by
    simp only [inverseFactor_apply,← Finset.mul_sum]
    have hpow := add_pow (-1:ℝ) 1 (m-k)
    simp only [one_pow,mul_one,neg_add_cancel] at hpow
    rw [← hpow]
    rcases lt_trichotomy m k with hmk | rfl | hmk
    · simp [Nat.choose_eq_zero_of_lt hmk,hmk.ne]
    · simp
    · rw [zero_pow (by omega : m-k ≠ 0),mul_zero,ite_eq_right hmk.ne']
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero h

variable {B : Type} [Fintype B]

def inverseKernel (k n : B → ℕ) : ℝ := ∏ i, inverseFactor (k i) (n i)

theorem hasSum_inverseKernel (m k : B → ℕ) :
    HasSum (fun n => inverseKernel k n * falling m (k+n))
      (if m = k then (1:ℝ) else 0) := by
  let f := fun i (n : ℕ) => inverseFactor (k i) n * ((m i).descFactorial (k i+n) : ℝ)
  have h (i) : HasSum (f i) (if m i = k i then (1:ℝ) else 0) := hasSum_inverseFactor _ _
  have hu := (product_series B f _ h (fun i => (h i).summable.norm)).1
  have he : (∏ i, if m i = k i then (1:ℝ) else 0) = if m = k then (1:ℝ) else 0 := by
    by_cases hm : m = k
    · simp [hm]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
      rw [ite_eq_right hm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [he] at hu
  simpa only [f,Finset.prod_mul_distrib,inverseKernel,falling,Pi.add_apply] using hu

theorem summable_weight (A : B → ℝ) : Summable (weight A) := by
  have h (i : B) := Real.summable_pow_div_factorial (A i)
  exact (product_series B _ _ (fun i => (h i).hasSum) (fun i => (h i).norm)).1.summable

theorem abs_inverseKernel_mul (A : B → ℝ) (k n : B → ℕ) :
    |inverseKernel k n| * ratePower A (k+n) = weight A k * weight A n := by
  rw [inverseKernel,Finset.abs_prod,ratePower,weight,weight,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [inverseFactor,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_nonneg (by positivity : 0 ≤ ((k i).factorial : ℝ) * (n i).factorial),Pi.add_apply,
    pow_add]
  ring

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
