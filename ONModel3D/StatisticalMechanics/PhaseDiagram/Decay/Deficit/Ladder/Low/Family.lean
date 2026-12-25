module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop

/-! The stopped cumulants of a walk as a family of paths, to which the low orders apply.
positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known Same sign)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K}

namespace Stop

variable (S : Stop T) {Q : V → Ω → ℝ}

/-- The cumulants along a record up to the stopping time. -/
def path (hQ : ∀ x, Walk.Tame μ (Q x)) (ξ : Record K) : Flow V K :=
  flow T Q ξ (S.time ξ) (S.le ξ) hQ (S.good ξ)

/-- The known factor between the kick of a report and the noise. -/
def factor (k : Fin K) (ξ : Record K) : ℝ := upTo (S.time ξ) k (1 / (1 - T.drift k ξ ^ 2))

/-- The replies of the first order to the drift. -/
def first (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ) (ξ : Record K) (k : Fin K) (x : V) : ℝ :=
  upTo (S.time ξ) k (driftAt T Q v k ξ ![x])

/-- The replies of the second order to the drift. -/
def second (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ) (ξ : Record K) (k : Fin K) (x y : V) :
    ℝ := upTo (S.time ξ) k (driftAt T Q v k ξ ![x,y])

/-- The stopped cumulants are a family of paths on the tree of the stopped law. -/
theorem family [Fintype V] [DecidableEq V] (hQ : ∀ x, Walk.Tame μ (Q x)) {m N : ℕ}
    (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) (hS : Sweep step start)
    (hN : ∀ x u, (step (x,u)).val < start x u + N) {γ : Fin K → Record K → ℝ}
    {v : Fin K → Record K → Ω → ℝ} (hv : ∀ k ξ, Walk.Tame μ (v k ξ))
    (hs : ∀ k ξ ω, T.signal k ξ ω = γ k ξ * Q (step.symm k).1 ω + v k ξ ω) {l : ℝ} (hl : 0 ≤ l)
    (hg : ∀ k ξ, γ k ξ ^ 2 ≤ l / m) :
    Family S.chance.tree S.chance.noise (S.path hQ) S.factor step start
      (fun ξ k => upTo (S.time ξ) k (γ k ξ)) (S.first Q v) (S.second Q v) (4*l) N where
  observed ξ := flow_observed (S.le ξ) hQ (S.good ξ) step start hS hN (fun k => hv k ξ)
    (fun k => hs k ξ) hl fun k => hg k ξ
  symmetric ξ := flow_symmetric T Q ξ (S.le ξ) hQ (S.good ξ)
  drift ξ k x y := by rw [second, second, pair_drift]
  strength k ξ := by
    change upTo (S.time ξ) k (T.strength k ξ) = S.chance.noise k.val ξ * S.factor k ξ
    by_cases h : k.val < S.time ξ
    · rw [Chance.noise_eq, factor, upTo_of_lt h, upTo_of_lt h, chance]
      dsimp only
      rw [upTo_of_lt h, mul_one_div]
      rfl
    · rw [factor, upTo_of_ge h, upTo_of_ge h, mul_zero]
  known k ξ ξ' h := by
    have h1 : (k.val < S.time ξ) = (k.val < S.time ξ') := S.known k.val ξ ξ' h
    have h2 (a : ℝ) : upTo (S.time ξ) k a = upTo (S.time ξ') k a := by simp only [upTo, h1]
    have h3 : S.factor k ξ = S.factor k ξ' := by
      rw [factor, factor, h2, drift_known T k ξ ξ' h]
    have h4 : (S.path hQ ξ).second k = (S.path hQ ξ').second k := by
      funext x y
      rw [path, path, flow_second, flow_second, h2]
      exact congrArg _ (replyAt_known T Q k ![x,y] ξ ξ' h)
    have h5 : (S.path hQ ξ).third k = (S.path hQ ξ').third k := by
      funext x y z
      change upTo (S.time ξ) k (replyAt T Q k ξ ![x,y,z]) = upTo (S.time ξ') k (replyAt T Q k ξ' ![x,y,z])
      rw [h2]
      exact congrArg _ (replyAt_known T Q k ![x,y,z] ξ ξ' h)
    change ((S.factor k ξ, k.val < S.time ξ), ((S.path hQ ξ).second k, (S.path hQ ξ).third k)) =
      ((S.factor k ξ', k.val < S.time ξ'), ((S.path hQ ξ').second k, (S.path hQ ξ').third k))
    rw [h3, h4, h5, h1]

end Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
