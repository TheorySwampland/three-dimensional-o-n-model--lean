module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Definition

/-! Auxiliary field parameters and the scalar estimates used in slice (6)
and the weak-field band estimate of gap (6)–(10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter

open Annulus (width)

def v (s : ℝ) : ℝ := s ^ (-19/10 : ℝ)

def ε (s : ℝ) : ℝ := s ^ (-1/100 : ℝ)

def δ (s : ℝ) : ℝ := s * (v s * s) ^ (6/5 : ℝ)

/-- Uniform estimates at the chosen time scale, for all admissible spatial
bands of the same susceptibility. -/
structure Bounds (s : ℝ) (n : ℕ) : Prop where
  one_le : 1 ≤ s
  log_pos : 0 < Real.log s
  width_pos : 0 < width s
  ε_pos : 0 < ε s
  ε_le : ε s ≤ 1
  v_pos : 0 < v s
  v_le : v s ≤ 1
  δ_nonneg : 0 ≤ δ s
  width_eq : s ^ 2 * (s / Real.log s) = s * (width s) ^ 2
  time_le : (n : ℝ) ^ 2 ≤ (width s) ^ 2
  slice_le : s ^ (11/3 : ℝ) * (s ^ 2 / (n : ℝ) ^ 3) ≤ s * (width s) ^ 2
  band : ∀ a : ℝ, 4 * width s ≤ a → a ≤ s → width s + 3 * n + 4 ≤ a
  weak : ∀ a : ℝ, 4 * width s ≤ a → a ≤ s → ε s ≤ (width s / a) ^ 2
  loss : ∀ a : ℝ, 4 * width s ≤ a → a ≤ s → δ s ≤ (width s / a) ^ 4
  near : s * δ s / (ε s) ^ 2 ≤ s / Real.log s
  error : ∀ a : ℝ, 4 * width s ≤ a → a ≤ s →
    (v s) ^ 2 * s ^ 3 * δ s / (ε s) ^ 2 ≤ (v s) ^ 2 * s * (width s) ^ 2 * (width s / a) ^ 4
  far : ∀ a : ℝ, 4 * width s ≤ a → a ≤ s →
    s ^ 2 / (n : ℝ) ^ 3 ≤ (v s) ^ 2 * s * (width s) ^ 2 * (width s / a) ^ 4

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter
end
