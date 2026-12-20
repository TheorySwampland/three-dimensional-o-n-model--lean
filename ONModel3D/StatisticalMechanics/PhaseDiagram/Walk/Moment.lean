module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Marginal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Convolution

/-! Exact three-coordinate return probabilities, ising-ii/random.md,
lines 126–132. Odd returns vanish, and even returns use the same integer
as the certified finite computation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open MeasureTheory Real

def marginal (n : ℕ) := ∫ x : Angle, cos x.val ^ n ∂circle

theorem moment_eq (n : ℕ) :
    moment n = convolution (convolution marginal marginal) marginal n / 3^n := by
  let u (x : Angle) := cos x.val
  have hu : Continuous u := Real.continuous_cos.comp continuous_subtypeVal
  let v (p : Angle × Angle) := u p.1 + u p.2
  have hv : Continuous v := (hu.comp continuous_fst).add (hu.comp continuous_snd)
  have he : (fun m : ℕ => ∫ p, v p ^ m ∂circle.prod circle) = convolution marginal marginal :=
    funext fun m => prod_moment circle circle hu hu m
  rw [moment]
  simp only [symbol,div_pow,integral_div,grid]
  exact congrArg (· / (3:ℝ)^n) ((prod_moment (circle.prod circle) circle hv hu n).trans
    (by rw [he]; rfl))

theorem moment_even (n : ℕ) : moment (2*n) = (count n : ℝ) / 36^n := by
  rw [moment_eq, triple_count (a := marginal) integral_cos_odd integral_cos_even,
    div_div, pow_mul, ← mul_pow]
  norm_num

theorem moment_odd (n : ℕ) : moment (2*n+1) = 0 := by
  have h : ∀ j, marginal (2*j+1) = 0 := integral_cos_odd
  rw [moment_eq,convolution_odd (convolution_odd h h) h,zero_div]

theorem moment_nonneg (n : ℕ) : 0 ≤ moment n := by
  rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [← two_mul,moment_even]
    positivity
  · rw [moment_odd]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
