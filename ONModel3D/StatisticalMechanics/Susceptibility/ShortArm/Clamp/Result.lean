module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Continuous
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Power
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Result
import Mathlib.Tactic

/-! Compare wall laws even with different sets of free signs.
The threshold is independent of both boundary records and the test. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp

open Filter
open ExternalField (Profile)
open LeeYang (mean)

variable {N : ℕ+} {β : ℝ}

theorem compare_bound (hβ : 0 < β) (j : Fin N) (h : ℝ) (P : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (a a' : Fin N) (w w' : Profile N)
        (J : K → ↥(box r) → ℝ) (J' : K' → ↥(box r) → ℝ),
      Data β j h r w J → Data β j h r w' J' →
      ∀ F : Pattern N (box r) → ℝ, Continuous F → (∀ σ, F σ ∈ Set.Icc 0 B) →
        mean (action β a j n r w J) F ≤
          (1 + 1/(n:ℝ)) * mean (action β a' j n r w' J') F + B/(n:ℝ)^P := by
  filter_upwards [eventually_ge_atTop 8,Energy.estimate hβ.le j h,Cap.bound hβ j h (P+1)]
    with n hn he hp r hl hu K K' inst inst' a a' w w' J J' hw hw' F hF hf
  obtain ⟨c,hc⟩ := he r hl hu K a w J hw
  obtain ⟨d,hd⟩ := he r hl hu K' a' w' J' hw'
  exact power_bound (by exact_mod_cast hn : 8 ≤ (n:ℝ)) P
    (continuous_action β a j n r w J) (continuous_action β a' j n r w' J')
    (good_measurable j n r) (hp r hl hu K a w J hw) (hp r hl hu K' a' w' J' hw')
    hc hd hF hB hf

theorem compare (hβ : 0 < β) (j : Fin N) (h : ℝ) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (a a' : Fin N) (w w' : Profile N)
        (J : K → ↥(box r) → ℝ) (J' : K' → ↥(box r) → ℝ),
      Data β j h r w J → Data β j h r w' J' →
      ∀ F : Pattern N (box r) → ℝ, Continuous F → (∀ σ, F σ ∈ Set.Icc 0 1) →
        mean (action β a j n r w J) F ≤
          (1 + 1/(n:ℝ)) * mean (action β a' j n r w' J') F + 1/(n:ℝ)^P :=
  compare_bound hβ j h P 1 zero_le_one

theorem abs_sub (hβ : 0 < β) (j : Fin N) (h : ℝ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
      ∀ (K K' : Type) [Fintype K] [Fintype K'] (a a' : Fin N) (w w' : Profile N)
        (J : K → ↥(box r) → ℝ) (J' : K' → ↥(box r) → ℝ),
      Data β j h r w J → Data β j h r w' J' →
      ∀ F : Pattern N (box r) → ℝ, Continuous F → (∀ σ, F σ ∈ Set.Icc 0 B) →
        |mean (action β a j n r w J) F - mean (action β a' j n r w' J') F| ≤
          2*B/(n:ℝ) := by
  filter_upwards [compare_bound hβ j h 1 B hB.le]
    with n h₁ r hl hu K K' inst inst' a a' w w' J J' hw hw' F hF hf
  refine difference (Nat.cast_nonneg n) (continuous_action β a j n r w J)
    (continuous_action β a' j n r w' J') hF hf ?_ ?_
  · simpa only [pow_one] using h₁ r hl hu K K' a a' w w' J J' hw hw' F hF hf
  · simpa only [pow_one] using h₁ r hl hu K' K a' a w' w J' J hw' hw F hF hf

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp
