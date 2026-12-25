module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Terminal

/-! The tables of the orders between `L` and `J` before the first report, slow/junction.md, the
section on the first tables. No site has been read, so the mirror lies behind the whole slab
and every table is ahead of it by a gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory

variable {N : ℕ+}

open scoped Classical in
/-- The tables corrected to the third order have small second moments before the first report, at
every order from `L` to `J`, after a screening which fails with a small probability. The bound
holds for every density below the tests whose low cumulants are small on short intervals. -/
def TerminalStart (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β > (0:ℝ),
    ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R =>
      ∀ s : ℝ, 0 < s → s ≤ 1 →
      let S := slab s ((n:ℝ)^(-a)) R
      let L := firstOrder κ n
      let J := lastOrder A R
      let Q := scaled i j ν R S
      ∃ ζ : ℕ → SpinConfiguration N → ℝ, (∀ r, Measurable (ζ r)) ∧ (∀ r σ, ζ r σ = 0 ∨ ζ r σ = 1) ∧
        (∑ r ∈ Finset.Icc L J, ∫ σ, (1 - ζ r σ) ∂ν.toMeasure) ≤ Real.exp (-((n:ℝ)^κ)^β) ∧
        ∀ r, L ≤ r → r ≤ J → ∀ h : SpinConfiguration N → ℝ, Measurable h →
          (∀ σ, 0 ≤ h σ ∧ h σ ≤ 1) → 1/8 ≤ ∫ σ, h σ ∂ν.toMeasure → (∀ σ, h σ ≤ 2 * ζ r σ) →
            LowSmall (tilted ν.toMeasure h) Q 0 R r A →
              ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
                Schatten.norm 4 (gram (fun F => ∫ σ, ζ r σ * F σ ∂ν.toMeasure)
                  fun (x : {x : Fin r → ↥S // x e ∈ band S t u R}) σ =>
                    Real.sqrt (shape A L R x.val) *
                      Tensor.third (tilted ν.toMeasure h) Q x.val σ) ^ (1/2 : ℝ) ≤
                  (r:ℝ) ^ (0.4 * (r:ℝ)) * u ^ (1/16 : ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
