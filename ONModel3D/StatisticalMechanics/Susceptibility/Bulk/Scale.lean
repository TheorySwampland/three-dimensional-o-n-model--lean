module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Axis
public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Parameter.Result

/-! Choose one time scale at which the short-time weighted mass and the
squared tail obey simultaneous bounds. The choice is available uniformly
in the field, temperature, and number of spin components. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk

open Filter
open Stiffness.Slab (fieldKernel)

theorem selection :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, ∀ {N : ℕ+} {β h : ℝ} {i j : Fin N},
      2 ≤ N.val → i ≠ j → 0 < β → 0 < h → (∑' x, fieldKernel β i j h x) = s →
      ∃ n : ℕ, 2 ≤ n ∧ Parameter.Bounds s n ∧
        Scale.J n (fieldKernel β i j h) ≤ C * (s / Real.log s) ∧
        Scale.tailSq n (fieldKernel β i j h) ≤ C * (s^2 / (n : ℝ)^3) := by
  obtain ⟨A,hA,ha⟩ := Kernel.scale_input
  refine ⟨237600*A, by positivity, ?_⟩
  filter_upwards [Parameter.eventually, Real.tendsto_log_atTop.eventually_ge_atTop 100] with s hps hs
  intro N β h i j hN hij hβ hh he
  have ht := ha hN hij hβ hh he
  obtain ⟨n,hn,hn₁,hn₂,hj⟩ := ht.exists_scale hs
  refine ⟨n,hn,hps n hn₁ hn₂,?_,?_⟩
  · exact hj.trans_eq (mul_div_assoc _ _ _)
  have h₁ : 1 ≤ n := by omega
  apply (ht.tailSq_le h₁).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hA.le)
    (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk
