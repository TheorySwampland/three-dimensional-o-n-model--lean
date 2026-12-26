module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Increment

/-! Summing over Euclidean coordinates gives the linear growth bound for vector observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

variable {J : Type} [Fintype J] {f : Layer N L → EuclideanSpace ℝ J}

theorem displacement (β : ℝ) (hm : 0 < m) (hf : Continuous f) :
    (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂pair N L β m) =
      ∑ j, ∫ z, (f z.1 j - f z.2 j)^2 ∂pair N L β m := by
  have := pair_probability N L β hm
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine integral_finsetSum _ fun j _ => ?_
  have hc : Continuous fun x => f x j := (EuclideanSpace.proj j).continuous.comp hf
  exact Charge.integrable_of_continuous _
    (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).pow 2)

theorem displacement_le (hβ : 0 ≤ β) (hm : 0 < m) (hf : Continuous f) :
    (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂pair N L β m) ≤
      (m:ℝ) * ∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂pair N L β 1 := by
  rw [displacement β hm hf, displacement β Nat.one_pos hf, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => increment_le hβ hm
    ⟨fun x => f x j, (EuclideanSpace.proj j).continuous.comp hf⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
