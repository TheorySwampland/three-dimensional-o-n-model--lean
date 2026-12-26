module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Scale

/-! The common constant of the weighted gain bounds contracts by a factor of two
up to the fixed logarithmic cost. Finite iteration suffices at each positive intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open Moderate Information Scan PhaseDiagram

variable {N : ℕ+} {a b : Fin N} {k R : ℕ} {hab : a ≠ b} {β s h v C K K' : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}

theorem Level.mono (hl : Level hab β s h P j v K) (he : K ≤ K') : Level hab β s h P j v K' := by
  refine ⟨hl.one.trans he, ?_⟩
  intro κ _ D q r w hw F hF
  exact (hl.bound D q r w hw F hF).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

namespace Model

variable (m : Model hab β s h P j v C)
include m

theorem improve_level (hl : Level hab β s h P j v K) :
    Level hab β s h P j v (K / 2 + loss C v) := by
  refine ⟨(loss_ge m.constant v).trans (le_add_of_nonneg_left (half_pos hl.pos).le), ?_⟩
  intro κ _ D q r w hw F hF
  obtain ⟨hd,hd'⟩ := m.avg_mem hw
  exact improve m.constant hl.pos.le m.pos (le_add_of_nonneg_right q.strength_nonneg)
    hd hd' (m.crude hw D hF) (fun _ hX hx hz => m.decomposition hl q hF hX hx hz hw)

theorem bootstrap : Level hab β s h P j v (4 * loss C v) := by
  have h₀ := loss_ge m.constant v
  have h (n : ℕ) : ∀ L, Level hab β s h P j v L → L ≤ n + 4 * loss C v →
      Level hab β s h P j v (4 * loss C v) := by
    induction n with
    | zero =>
      intro L hL hle
      exact hL.mono (by simpa using hle)
    | succ n ih =>
      intro L hL hle
      apply ih _ (m.improve_level hL)
      push_cast at hle
      linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨n,hn⟩ := exists_nat_ge (1 + 36 / Real.sqrt v)
  exact h n _ m.base_level (by linarith)

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
