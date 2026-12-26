module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family

/-! Replacing the initial pair and triple by their zero-field values for the static terms,
positive/pinch.md (6), (7). The actual replies and all increments stay unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} {K m N : ℕ} {Z₂ : V → V → ℝ} {Z₃ : V → V → V → ℝ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

namespace Flow

/-- The same increments with a prescribed pair and triple at the start. -/
def rebase (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ) : Flow V K where
  two k x y := F.two k x y - F.two 0 x y + Z₂ x y
  three k x y z := F.three k x y z - F.three 0 x y z + Z₃ x y z
  first := F.first
  second := F.second
  third := F.third
  θ := F.θ
  τ := F.τ
  τ_le := F.τ_le
  two_succ k h x y := by
    rw [F.two_succ k h]
    ring
  three_succ k h x y z := by
    rw [F.three_succ k h]
    ring

@[simp] theorem rebase_two_zero (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ) :
    (F.rebase Z₂ Z₃).two 0 = Z₂ := by funext x y; simp [rebase]

@[simp] theorem rebase_three_zero (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ) :
    (F.rebase Z₂ Z₃).three 0 = Z₃ := by funext x y z; simp [rebase]

theorem Symmetric.rebase (h : F.Symmetric) (h₂ : ∀ x y, Z₂ x y = Z₂ y x)
    (h₃ : ∀ x y z, Z₃ x y z = Z₃ y x z) (h₄ : ∀ x y z, Z₃ x y z = Z₃ x z y) :
    (F.rebase Z₂ Z₃).Symmetric where
  two k x y := by simp only [Flow.rebase,h.two _ x y,h₂ x y]
  swap k x y z := by simp only [Flow.rebase,h.swap _ x y z,h₃ x y z]
  last k x y z := by simp only [Flow.rebase,h.last _ x y z,h₄ x y z]
  second := h.second

end Flow

/-- The additional error in the first reply comes from the initial pair. -/
def shiftOne (F : Flow V K) (Z₂ : V → V → ℝ) (step : V × Fin m ≃ Fin K)
    (γ : Fin K → ℝ) (δ₁ : Fin K → V → ℝ) (k : Fin K) (x : V) :=
  δ₁ k x + γ k * (F.two 0 (step.symm k).1 x - Z₂ (step.symm k).1 x)

/-- The initial triple contributes to the second reply. -/
def shiftTwo (F : Flow V K) (Z₃ : V → V → V → ℝ) (step : V × Fin m ≃ Fin K)
    (γ : Fin K → ℝ) (δ₂ : Fin K → V → V → ℝ) (k : Fin K) (x y : V) :=
  δ₂ k x y + γ k * (F.three 0 (step.symm k).1 x y - Z₃ (step.symm k).1 x y)

theorem Observed.rebase (h : Observed F step start γ δ₁ δ₂ l N)
    (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ) :
    Observed (F.rebase Z₂ Z₃) step start γ (shiftOne F Z₂ step γ δ₁) (shiftTwo F Z₃ step γ δ₂)
      l N where
  sweep := h.sweep
  short := h.short
  nonneg := h.nonneg
  gain := h.gain
  strength := h.strength
  first k x := by simp only [Flow.rebase,shiftOne,h.first]; ring
  second k x y := by simp only [Flow.rebase,shiftTwo,h.second]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
