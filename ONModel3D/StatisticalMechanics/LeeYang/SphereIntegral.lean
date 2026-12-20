module

public import ONModel3D.StatisticalMechanics.LeeYang.SphereStep
public import ONModel3D.StatisticalMechanics.LeeYang.EvenMoment
public import ONModel3D.StatisticalMechanics.LeeYang.PartialExp

/-! Integrate the damped exponential term by term and identify the
normalized Laguerre polynomial, continuity/cone-source.md, lines 48–67
and 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory
open PhaseDiagram.Length (pole)

private theorem sum_pairs (f : ℕ → ℂ) (m : ℕ) :
    (∑ n ∈ Finset.range (2*m), f n) = ∑ j ∈ Finset.range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ m, add_assoc]

theorem integral_partialExp {N : ℕ+} (F : SpinSpace N →ₗ[ℝ] ℂ) (m : ℕ) :
    (∫ σ : Spin N, partialExp m 0 (F σ.val) ∂sphereLaw N) =
      ∑ j ∈ Finset.range (m+1), ((laguerre (N.val/2 : ℝ) m).coeff j : ℂ) *
        (-(∑ k : Fin N, F (pole k)^2) / (4 * (m : ℂ)))^j := by
  have hc : Continuous (fun σ : Spin N => F σ.val) :=
    F.continuous_of_finiteDimensional.comp continuous_subtypeVal
  have hi (n : ℕ) : Integrable (fun σ : Spin N =>
      (multiplier m n : ℂ) * F σ.val ^ n / n.factorial) (sphereLaw N) :=
    (((hc.pow n).const_mul _).div_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : (∫ σ : Spin N, F σ.val ^ 0 ∂sphereLaw N) = 1 := by simp
  simp only [partialExp, Nat.add_zero]
  rw [integral_finsetSum _ (fun n _ => hi n), ← Nat.mul_succ, sum_pairs]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [integral_div, integral_const_mul, sphereMoment_odd, mul_zero, zero_div, add_zero]
  exact laguerre_term (M := fun n => ∫ σ : Spin N, F σ.val ^ n ∂sphereLaw N)
    h0 (sphereMoment_step F) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
