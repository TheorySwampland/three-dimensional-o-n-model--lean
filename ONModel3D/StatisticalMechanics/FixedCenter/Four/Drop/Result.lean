module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop.Work
import Mathlib.Tactic

/-! A sufficiently fine mesh gives a time at which the expected loss across
the quarter-turn is controlled by the prescribed angular payment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop

open MeasureTheory Filter Four.Stream
open Regime (b C R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {t W P : ℝ} {n : ℕ} {u v : E → ℝ}

theorem uniform [Nonempty V] (hd : Fill.Degree G) (r : Regime.Small G.β t)
    (hv : ∀ e, |v e| ≤ t) (ha : ∀ e, |u e| ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < n →
      Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
        (Ready.D G.β * Fintype.card V * t^2) →
      ∀ W P : ℝ, (∀ θ ∈ Set.Icc (0:ℝ) (Real.pi/2), ∀ j ∈ Ito.later n,
        (∫ x, ∑ i, Rotation.rate G u (Ito.time (b t) n j.val) x i
          ∂Orbit.scene G θ (Ready.law G v t n) j) ≤
        Pay.err t * (∫ x, ∑ i, Difference.cost G u (b t) (Ito.time (b t) n j.val) x i
          ∂Orbit.scene G θ (Ready.law G v t n) j) +
        Pay.rest G.β (Ready.D G.β) W P t (Fintype.card V) (Fintype.card (Side E))
          (Tilted.gain G (fun e => 2*u e))) →
      ∃ j ∈ Ito.later n, Orbit.drop G u (b t) (Ready.law G v t n) j ≤
        Pay.turn G.β (Ready.D G.β) W P t (Fintype.card V) (Fintype.card (Side E))
          (Tilted.gain G u) (Tilted.gain G (fun e => 2*u e)) := by
  filter_upwards [work hd r hv ha] with n hY hn he W P hr
  have := Ready.probability r hv hn
  have hg := (Ready.valid r hv hn).good (C G.β t ^ 2)
  obtain ⟨j,hj,hb⟩ := Orbit.exists_drop_on u hn (law_ac hd r hv hn) r.window hg
    (err_nonneg r.pos) (fun θ _ => hY hn he θ) hr
  refine ⟨j,hj,hb.trans_eq ?_⟩
  rw [Pay.turn,mul_div_assoc]

theorem bound [Nonempty V] (hd : Fill.Degree G) (r : Regime.Small G.β t)
    (hv : ∀ e, |v e| ≤ t) (ha : ∀ e, |u e| ≤ 1) (W P : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n →
      Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
        (Ready.D G.β * Fintype.card V * t^2) →
      (∀ θ, ∀ j ∈ Ito.later n,
        (∫ x, ∑ i, Rotation.rate G u (Ito.time (b t) n j.val) x i
          ∂Orbit.scene G θ (Ready.law G v t n) j) ≤
        Pay.err t * (∫ x, ∑ i, Difference.cost G u (b t) (Ito.time (b t) n j.val) x i
          ∂Orbit.scene G θ (Ready.law G v t n) j) +
        Pay.rest G.β (Ready.D G.β) W P t (Fintype.card V) (Fintype.card (Side E))
          (Tilted.gain G (fun e => 2*u e))) →
      ∃ j ∈ Ito.later n, Orbit.drop G u (b t) (Ready.law G v t n) j ≤
        Pay.turn G.β (Ready.D G.β) W P t (Fintype.card V) (Fintype.card (Side E))
          (Tilted.gain G u) (Tilted.gain G (fun e => 2*u e)) := by
  filter_upwards [uniform hd r hv ha] with n h hn he hr
  exact h hn he W P (fun θ _ => hr θ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop
end
