module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic

/-! Convergence of all raw moments gives a bound for the even moments
after subtracting one constant. The shifted power is a finite sum of
raw powers, so no convergence of the functions is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

private theorem expand {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ) (a : ℝ) (m : ℕ) :
    Integrable (fun x => (f x - a) ^ m) μ ∧
      ∫ x, (f x - a) ^ m ∂μ =
        ∑ j ∈ range (m + 1), (∫ x, f x ^ j ∂μ) * ((-a) ^ (m - j) * (m.choose j : ℝ)) := by
  have he : (fun x => (f x - a) ^ m) = fun x =>
      ∑ j ∈ range (m + 1), f x ^ j * ((-a) ^ (m - j) * (m.choose j : ℝ)) := by
    funext x
    rw [sub_eq_add_neg, add_pow]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  have hi (j : ℕ) := (hf j).mul_const ((-a) ^ (m - j) * (m.choose j : ℝ))
  rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  exact sum_congr rfl fun j _ => integral_mul_const _ _

private theorem even_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : ∀ k : ℕ, Integrable (fun x => f x ^ k) μ) (a : ℝ) (r : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((f x - a) ^ 2) ^ (2 ^ r) ∂μ) =
      ENNReal.ofReal (∫ x, (f x - a) ^ (2 * 2 ^ r) ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (expand hf a _).1
    (.of_forall fun x => (even_two_mul (2 ^ r)).pow_nonneg (f x - a))]
  refine lintegral_congr fun x => ?_
  rw [pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]

theorem shift {u : ℕ → Signs.Draw → ℝ} {v : Joint.Output → ℝ}
    (hu : ∀ n k : ℕ, Integrable (fun y => u n y ^ k) bits)
    (hv : ∀ k : ℕ, Integrable (fun p => v p ^ k) referenceLaw)
    (hm : ∀ k : ℕ, Tendsto (fun n => ∫ y, u n y ^ k ∂bits)
      atTop (𝓝 (∫ p, v p ^ k ∂referenceLaw))) {a b : ℝ} {r : ℕ}
    (h : ∀ᶠ n in atTop, Signs.Power r (fun y => (u n y - a)^2) b) :
    (∫⁻ p, ENNReal.ofReal ((v p - a)^2) ^ (2 ^ r) ∂referenceLaw) ≤
      ENNReal.ofReal b ^ (2 ^ r) := by
  have ht : Tendsto (fun n => ∫ y, (u n y - a) ^ (2 * 2 ^ r) ∂bits) atTop
      (𝓝 (∫ p, (v p - a) ^ (2 * 2 ^ r) ∂referenceLaw)) := by
    simp only [(expand (hu _) a _).2, (expand hv a _).2]
    exact tendsto_finsetSum _ fun j _ => (hm j).mul_const _
  rw [even_moment hv]
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ht) ?_
  filter_upwards [h] with n hn
  exact (even_moment (hu n) a r).symm.trans_le hn.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
