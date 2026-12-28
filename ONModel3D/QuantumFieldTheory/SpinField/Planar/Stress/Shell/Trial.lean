module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample

/-!
# Small-scale probes tested at fixed integer ratios

Only a single plane at one fourth the outer radius will be needed.
The smaller prediction scales can all be chosen with integer
denominators, before taking the large-distance limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


/-- Continuous probes supported on a vanishing fraction of the sampling length. -/
structure Trial (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ → ℕ)
    (X : ℕ → Observable) : Prop where
  large : Tendsto n atTop atTop
  continuous : ∀ j, Continuous (X j)
  support : ∀ j, DependsOn (X j) (box (r j) : Set Site)
  small : ∀ k : ℕ, ∀ᶠ j in atTop, k * r j ≤ n j
  bounded : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ᶠ j in atTop, prediction (X j) (n j / k) ≤ C
  vanishes : Tendsto (fun j => mirror ν (X j) (n j / 4)) atTop (𝓝 0)

variable {n r : ℕ → ℕ}

theorem small_add_one (hn : Tendsto n atTop atTop)
    (hr : ∀ k : ℕ, ∀ᶠ j in atTop, k * r j ≤ n j) (k : ℕ) :
    ∀ᶠ j in atTop, k * (r j + 1) ≤ n j := by
  filter_upwards [hr (2 * k), hn.eventually_ge_atTop (2 * k)] with j hj hj'
  rw [mul_add, mul_one]
  rw [mul_assoc] at hj
  omega

theorem small_div (hn : Tendsto n atTop atTop)
    (hr : ∀ k : ℕ, ∀ᶠ j in atTop, k * r j ≤ n j) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j in atTop, r j < n j / k := by
  filter_upwards [small_add_one hn hr k] with j hj
  exact (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])

theorem floor_reciprocal (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ⌊(k : ℝ)⁻¹ * n⌋₊ = n / k := by
  rw [← div_eq_inv_mul]
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  apply (Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ (n : ℝ) / k)).mpr
  rw [le_div_iff₀ hk', div_lt_iff₀ hk']
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n k,
    by exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (n / k))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
