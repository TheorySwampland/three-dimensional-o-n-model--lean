module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Transverse
import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In an ordered phase the mean free distance along an axis grows slower than
the length, for every internal direction, continuity/stem.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem bddBelow_mileage (hβ : 0 ≤ β) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : SpinSpace N) (k : Fin 3) : BddBelow (Set.range fun n : ℕ => mileage β ν p k n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (mileage_nonneg hβ ν p k n) (Nat.cast_nonneg n)⟩

/-- The rate of the mean free distance vanishes in an ordered phase. -/
theorem tendsto_mileage_phase (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (hm : 0 < spontaneousMagnetization N β) (hp : ‖p‖ = 1) (k : Fin 3) :
    Tendsto (fun n : ℕ => mileage β ν p k n / n) atTop (𝓝 0) := by
  have hs := subadditive_mileage hN hβ hν.gibbs hν.stationary hp k
  have hb := bddBelow_mileage hβ.le ν p k
  have ht := hs.tendsto_lim hb
  have h0 : 0 ≤ hs.lim := ge_of_tendsto' ht fun n =>
    div_nonneg (mileage_nonneg hβ.le ν p k n) (Nat.cast_nonneg n)
  rcases h0.eq_or_lt with h | hl
  · rwa [← h] at ht
  have h1 (n : ℕ) : hs.lim * n ≤ mileage β ν p k n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, mul_zero]
      exact mileage_nonneg hβ.le ν p k 0
    · exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (hs.lim_le_div hb hn.ne')
  have h2 (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, 1 ≤ m ∧ mileage β ν p k m ≤ (hs.lim + ε) * m := by
    obtain ⟨m, hm1, hm2⟩ := ((ht.eventually_le_const (lt_add_of_pos_right _ hε)).and
      (eventually_ge_atTop 1)).exists
    exact ⟨m, hm2, (div_le_iff₀ (Nat.cast_pos.mpr hm2)).mp hm1⟩
  obtain ⟨ρ, hρ, hρ', h⟩ := exists_apart hN hβ hν hp k hl h1 h2
  exfalso
  by_cases h3 : ⟪p, magnetization ν⟫_ℝ = 0
  · exact not_apart_transverse hN hβ hν hm (u := unitSpin p hp) h3 k hl hρ hρ' h
  · exact not_apart_oblique hN hβ hν hp h3 k hl h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
