module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Term
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family

/-! The observation equation on every live step of the common stop, including the two
one-sided corrections, the cross drift, and both discrete remainders. See positive/companion.md
(3), (4), with the discrete correction in work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory
open Report (Record sign)
open Walk (Entry)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}

namespace Walk

/-- The cross term kept as ordinary drift. -/
def crossFlux (T : Walk μ K) (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V) : ℝ :=
  Pair.singles (T.reports Q k ξ) (T.otherHeat Q k ξ) a b

/-- The gain in the derivative part of the noise in units of the centered report. -/
def riseGain (T : Walk μ K) (k : Fin K) (ξ : Record K) (γ : ℝ) : ℝ :=
  γ / (1 - T.drift k ξ ^ 2)

theorem riseGain_le {k : Fin K} {ξ : Record K} (hd : |T.drift k ξ| ≤ 1/2) {γ : ℝ} (hg : 0 ≤ γ) :
    0 ≤ T.riseGain k ξ γ ∧ T.riseGain k ξ γ ≤ 2 * γ := by
  have h : 3/4 ≤ 1 - T.drift k ξ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (T.drift k ξ)]
  have h1 : 0 < 1 - T.drift k ξ ^ 2 := by linarith
  rw [riseGain, div_le_iff₀ h1]
  exact ⟨div_nonneg hg h1.le, by nlinarith⟩

end Walk

namespace Low.Stop

variable (S : Stop T) {Q : V → Ω → ℝ} {k : Fin K} {ξ : Record K}

theorem noise_live (hl : k.val < S.time ξ) :
    S.chance.noise k ξ = sign (ξ k) - T.drift k ξ := by
  rw [Chance.noise_eq]
  exact congrArg (sign (ξ k) - ·) (upTo_of_lt hl _)

/-- The drift on live steps. The signs agree with the drift convention of `Walk.rest`. -/
theorem rest_live (hl : k.val < S.time ξ) (Q : V → Ω → ℝ) (v : Ω → ℝ) (a b : Entry V) :
    T.rest Q (S.chance.noise k ξ) k ξ a b =
      -(T.leftFlux Q k ξ a b + T.leftFlux Q k ξ b a + T.crossFlux Q k ξ a b) +
        T.extraTable Q k ξ a b v + T.mixedTable Q k ξ a b v := by
  rw [S.noise_live hl, T.rest_eq Q k ξ a b v, T.fluxTable_eq Q (S.good ξ k hl).1]
  rfl

/-- The rising-row equation with the gain of the centered report. -/
theorem heat_live (hl : k.val < S.time ξ) (hQ : ∀ x, Walk.Tame μ (Q x))
    {v : Ω → ℝ} {γ : ℝ} {z : V} (hv : Walk.Tame μ v)
    (hs : ∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω)
    (hr : ∀ ω, T.raw k ξ ω = γ * Q z ω) (a b : Entry V) :
    T.heat Q k ξ a b =
      T.riseGain k ξ γ * T.pairTable Q k.val ξ (Walk.prepend z a) b +
        -(T.lowerTable Q k ξ v a b / (1 - T.drift k ξ ^ 2)) :=
  Walk.heat_eq_rise hQ hv (S.good ξ k hl).1 hs hr a b

end Low.Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
