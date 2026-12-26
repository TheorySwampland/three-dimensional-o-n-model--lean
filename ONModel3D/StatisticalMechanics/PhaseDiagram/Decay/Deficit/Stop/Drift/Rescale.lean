module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Operation
import Mathlib.Tactic.FieldSimp

/-! Incorporating the common insertion coefficient in the full and local costs. This allows
the constants in the division estimate to be independent of the model parameters. See
positive/insert.md (8), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C : Type} [Fintype R] [Fintype C]
  [DecidableEq R] [DecidableEq C] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)} {θ c₀ γ : ℝ}

omit [Fintype Ω] in
theorem tick_rescale (x : ℕ → Ω → ℝ) (M : ℕ) (d : ℝ) (j : ℕ) (ω : Ω) :
    Row.tick (fun j ω => c₀^2 * x j ω) M (d^2) j ω = Row.tick x M ((d/c₀)^2) j ω := by
  apply Fin.ext
  simp only [Row.tick, ← mul_sum, div_pow, div_div_eq_mul_div]
  ring_nf

/-- Multiply both costs by the same factor and the clock by its square. -/
def Term.rescale (S : Term T K R C fixed θ c₀ γ) (hc : 0 < c₀) :
    Term T K R C fixed θ 1 γ where
  drift := S.drift
  clock j ω := c₀^2 * S.clock j ω
  size ω J := c₀ * S.size ω J
  full ω := c₀ * S.full ω
  known j hj := (S.known j hj).comp (c₀^2 * ·)
  clock_nonneg j ω := mul_nonneg (sq_nonneg _) (S.clock_nonneg j ω)
  size_nonneg ω J := mul_nonneg hc.le (S.size_nonneg ω J)
  full_nonneg ω := mul_nonneg hc.le (S.full_nonneg ω)
  splits ω J hJ := by
    rw [one_mul,Real.mul_rpow hc.le (S.size_nonneg ω J),Real.mul_rpow hc.le (S.full_nonneg ω),
      mul_mul_mul_comm,← Real.rpow_add hc,sub_add_cancel,Real.rpow_one]
    exact S.splits ω J hJ
  small {M} hM {d} hd ω hω {q} f hf := by
    have h₁ : S.full ω ≤ d/c₀ := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hω)
    have h₂ := S.small hM (div_pos hd hc) ω h₁ f fun i e he =>
      ⟨by simpa only [tick_rescale] using (hf i e he).1,(hf i e he).2⟩
    simp only [mul_pow,← mul_sum]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg c₀)).trans_eq ?_
    field_simp

theorem Paid.rescale {τ : Ω → ℕ} {n : ℕ} {F : Fin K → Ω → Matrix R C ℝ} {a : Ω → ℝ}
    (h : Paid T K fixed θ c₀ γ τ n F a) (hc : 0 < c₀) :
    Paid T K fixed θ 1 γ τ n F (fun ω => c₀ * a ω) := by
  obtain ⟨S,hS,hF,ha⟩ := h
  refine ⟨fun i => (S i).rescale hc,fun i ω => mul_le_mul_of_nonneg_left (hS i ω) hc.le,
    hF,fun ω => ?_⟩
  exact (mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (ha ω) hc.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
