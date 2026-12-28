module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Draw
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Sum the paired coefficient estimate for a bounded random variable.
Division is only by the strictly positive exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open NonGaussian.LeeYang

private def slope (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ) / 2 * convolution m n

private theorem slope_eq (m : ℕ → ℝ) (n : ℕ) :
    slope m n = ∑ i ∈ Finset.range (n+1),
      momentCoeff m i * ((↑(n-i) : ℝ) * momentCoeff m (n-i)) := by
  let F (i : ℕ) := momentCoeff m i * ((↑(n-i) : ℝ) * momentCoeff m (n-i))
  have he := Finset.sum_range_reflect F (n+1)
  rw [Nat.add_sub_cancel] at he
  change slope m n = ∑ i ∈ Finset.range (n+1), F i
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [two_mul (∑ i ∈ Finset.range (n+1), F i),← he]
  conv_rhs => rhs; rw [he]
  rw [← Finset.sum_add_distrib,slope,convolution,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [F,Nat.sub_sub_self h,Nat.cast_sub h]
  ring

variable {m : ℕ → ℝ} {Z M : ℝ}

theorem derivative_bound (hm : HasSplitApproximation m)
    (hz : HasSum (momentCoeff m) Z) (hp : 0 < Z)
    (hd : HasSum (fun n : ℕ => (n : ℝ) * momentCoeff m n) M) :
    m 2 - (3 * m 2 ^ 2 - m 4) / 6 ≤ M / Z := by
  have ha : HasSum (convolution m) (Z * Z) := by
    have h := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr hz.summable) (summable_norm_iff.mpr hz.summable)
    rw [hz.tsum_eq] at h
    exact h
  have hb : HasSum (slope m) (Z * M) := by
    have h := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr hz.summable) (summable_norm_iff.mpr hd.summable)
    rw [hz.tsum_eq,hd.tsum_eq] at h
    exact h.congr_fun (fun n => slope_eq m n)
  have h1 : m 1 = 0 := hm.odd 0
  have h3 : m 3 = 0 := hm.odd 1
  have hu : (∑ i ∈ Finset.range 2, convolution m i) = 1 := by
    norm_num [Finset.sum_range_succ,convolution,momentCoeff,hm.mass,h1]
  have hv : (∑ i ∈ Finset.range 4, slope m i) = m 2 := by
    norm_num [Finset.sum_range_succ,slope,convolution,momentCoeff,hm.mass,h1,h3,Nat.factorial]
  have hs := hasSum_le (f := fun n => m 2 * convolution m (n + 2))
    (g := fun n => slope m (n + 4) + ((3 * m 2 ^ 2 - m 4) / 6) * convolution m n)
    (fun n => by simpa only [slope,Nat.cast_add,Nat.cast_ofNat] using coefficient hm n)
    (((hasSum_nat_add_iff' 2).mpr ha).mul_left _)
    (((hasSum_nat_add_iff' 4).mpr hb).add (ha.mul_left _))
  rw [hu,hv] at hs
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
end
