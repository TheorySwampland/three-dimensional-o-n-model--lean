module

public import ONModel3D.StatisticalMechanics.CenterKernel.Start
public import ONModel3D.StatisticalMechanics.CenterKernel.Bad
public import ONModel3D.StatisticalMechanics.CenterKernel.PairError
public import ONModel3D.StatisticalMechanics.CenterKernel.Intersect
import Mathlib.Tactic.Linarith

/-! A common separation event on the whole strip, center-kernel/rigid.md,
lines 85–90 and center-kernel/latent.md, line 63. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

variable {N : ℕ+} (c : Comparison N)

def good (a b : ℕ) (δ : ℝ) (σ τ : SpinConfiguration N) : Prop :=
  δ^2 ≤ c.posterior a σ - c.posterior a τ ∧
    ¬(c.bad a b δ σ ∨ c.bad a b δ τ) ∧ c.errors a b σ τ ≤ 16/δ^2

theorem good_le (hβ : 0 ≤ c.β) {a b j₀ : ℕ} (hj : 1 ≤ j₀)
    (ha : j₀ ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L) {δ : ℝ} (hd : 0 < δ)
    (ht : δ ≤ c.gap j₀) (hs : c.value b - c.value a ≤ δ^6/64)
    {π} (hπ : Plan (c.band a b) c.left c.right π) :
    δ^2/8 ≤ π.toMeasure.real {z | c.good a b δ (fillRegion (c.band a b) c.ω z.1)
      (fillRegion (c.band a b) c.ω z.2)} := by
  obtain ⟨hi, he⟩ := c.errors_integral hβ (hj.trans ha) hab hb hπ
  exact probability_joint π hd (c.start_le hβ hj ha hab hb hd ht hπ)
    (c.bad_le hβ (hj.trans ha) hab hb hd hs hπ) hi (fun _ => c.errors_nonneg a b _ _) he

theorem good_gap {a b j : ℕ} {δ : ℝ} {σ τ : SpinConfiguration N}
    (hg : c.good a b δ σ τ) (hj : j ∈ Finset.Icc a b) :
    δ^2/2 ≤ c.posterior j σ - c.posterior j τ := by
  have hσ : |c.posterior j σ - c.posterior a σ| < δ^2/4 :=
    lt_of_not_ge fun h => hg.2.1 (.inl ⟨j, hj, h⟩)
  have hτ : |c.posterior j τ - c.posterior a τ| < δ^2/4 :=
    lt_of_not_ge fun h => hg.2.1 (.inr ⟨j, hj, h⟩)
  linarith only [hg.1, (abs_lt.mp hσ).1, (abs_lt.mp hτ).2]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
end
