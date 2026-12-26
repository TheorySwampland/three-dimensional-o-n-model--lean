module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Factor

/-! A factor on each side for every admissible cumulant block. The only extra condition
is that a one-sided block contain a coarse endpoint, which is the Wick exclusion rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open MeasureTheory
open Cumulant.Count (kernel Narrow)

variable {N : ℕ+} {a b : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β ρ : ℝ}

theorem kernel_factor (h : Setting β ν a b) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double a b ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ g : ℕ, ⌊L / (n:ℝ)^20⌋₊ ≤ g → ∀ p : ℤ,
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ n →
          ∀ (x : ι → Site) (A C : Finset ι), Plane p g x A → (A = ∅ ∨ A = univ → C.Nonempty) →
            let Y := double a b ν R * (R/L)^ρ
            |kernel a b ν x| ≤ factor a b ν n L Y (coarse C A) (fun i => x i) *
              factor a b ν n L Y (coarse C Aᶜ) (fun i => x i) := by
  obtain ⟨n₀,hn,hk⟩ := kernel_plane h hρ₀ hρ C₀
  refine ⟨n₀,hn,fun n hn R hR hrec L hL hlr g hg p ι _ _ hd hdn x A C hx hc => ?_⟩
  dsimp only
  have hb := (Growth.profile h.state h.ne).double_pos R
  have hY : 0 ≤ double a b ν R * (R/L)^ρ := by positivity
  by_cases ht : Narrow L x ∧ (A = ∅ ∨ A = univ)
  · have he := hc ht.2
    rcases ht with ⟨ht,h₁ | h₁⟩
    · rw [factor_empty h₁ C x, one_mul]
      exact factor_whole (A := Aᶜ) (by simp [h₁]) hd he ht hY
    · rw [factor_empty (A := Aᶜ) (by simp [h₁]) C x, mul_one]
      exact factor_whole h₁ hd he ht hY
  · exact (hk n hn R hR hrec L hL hlr g hg p ι hd hdn x A hx ht).trans (factor_both hY C A x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
