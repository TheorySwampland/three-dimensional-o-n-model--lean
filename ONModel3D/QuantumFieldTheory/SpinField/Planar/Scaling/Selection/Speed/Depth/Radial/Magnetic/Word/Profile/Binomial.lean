module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Series

/-! Uniform polynomial control of the normalized reference root
at a prescribed jet order. Only the finitely many binomial
coefficients visible at this order are charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset WordJet PowerSeries
open scoped Classical

def rootCost (k : ℕ) : ℝ :=
  4 + ∑ i ∈ range (k+1), |coeff i (binomialSeries ℝ (1/2:ℝ))|

theorem four_le (k : ℕ) : 4 ≤ rootCost k :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

private theorem norm_pow (k : ℕ) (p : Direction) (n : ℕ) :
    testNorm k 1 (p^n) ≤ (testNorm k 1 p)^n := by
  induction n with
  | zero => simp [testNorm]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_right ih (apply_nonneg ..))

theorem subst_bound (k : ℕ) (p g : Direction) (hz : constantCoeff p = 0)
    {B : ℝ} (hb : 1 ≤ B) (hp : testNorm k 1 p ≤ B) :
    testNorm k 1 (g.subst p) ≤ (∑ i ∈ range (k+1), |coeff i g|) * B^k := by
  let f := fun i => C (coeff i g) * p^i
  have he (n : ℕ) (hn : n ∈ range (k+1)) :
      coeff n (g.subst p) = coeff n (∑ i ∈ range (k+1), f i) := by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hz),map_sum]
    have hs : Function.support (fun i : ℕ => coeff i g • coeff n (p^i)) ⊆ ↑(range (k+1)) := by
      intro i hi
      apply mem_range_succ_iff.mpr
      by_contra! hki
      have h₀ : coeff n (p^i) = 0 := coeff_of_lt_order n
        ((Nat.cast_lt.mpr ((mem_range_succ_iff.mp hn).trans_lt hki)).trans_le
          (le_order_pow_of_constantCoeff_eq_zero i hz))
      exact hi (by simp only [h₀,smul_zero])
    rw [finsum_eq_sum_of_support_subset _ hs]
    simp only [f,coeff_C_mul,smul_eq_mul]
  have ha : testNorm k 1 (g.subst p) = testNorm k 1 (∑ i ∈ range (k+1), f i) := by
    rw [testNorm,radius_eq,radius_eq]
    exact sum_congr rfl fun i hi => by rw [he i hi]
  rw [ha,sum_mul]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun i hi => ?_)
  rw [show f i = C (coeff i g) * p^i from rfl,test_scale]
  exact mul_le_mul_of_nonneg_left ((norm_pow k p i).trans
    ((pow_le_pow_left₀ (apply_nonneg ..) hp _).trans
      (pow_le_pow_right₀ hb (mem_range_succ_iff.mp hi)))) (abs_nonneg _)

theorem root_bound (k : ℕ) (p : Direction) (hz : coeff 0 p = 1)
    {B : ℝ} (hb : 1 ≤ B) (hp : testNorm k 1 p ≤ B) :
    testNorm k 1 (referenceRoot p) ≤ (rootCost k * B)^(k+1) := by
  have h : 4 ≤ rootCost k := four_le k
  have h₁ : rootCost k ≤ rootCost k * B :=
    le_mul_of_one_le_right (by linarith) hb
  have h₂ : testNorm k 1 (p-1) ≤ rootCost k * B := by
    refine (map_sub_le_add ..).trans ?_
    rw [test_one]
    linarith only [hp,hb,mul_le_mul_of_nonneg_right h (zero_le_one.trans hb)]
  have h₀ : constantCoeff (p-1) = 0 := by
    rw [map_sub,map_one,← coeff_zero_eq_constantCoeff_apply,hz,sub_self]
  rw [pow_succ']
  exact (subst_bound k (p-1) _ h₀ (by linarith only [h,h₁]) h₂).trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)).trans h₁)
      (pow_nonneg (by linarith) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
