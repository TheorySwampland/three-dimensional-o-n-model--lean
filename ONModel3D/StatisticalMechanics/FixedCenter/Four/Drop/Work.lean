module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop.Law
import Mathlib.Tactic

/-! Use one field unit per site as the mesh tolerance. The resulting
threshold is independent of the rotation angle and the two downstream prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop

open MeasureTheory Filter Four.Stream
open Regime (b C R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {t W P : ℝ} {n : ℕ} {u v : E → ℝ}

theorem err_nonneg (ht : 0 < t) : 0 ≤ Pay.err t := by
  unfold Pay.err
  positivity

theorem work [Nonempty V] (hd : Fill.Degree G) (r : Regime.Small G.β t)
    (hv : ∀ e, |v e| ≤ t) (ha : ∀ e, |u e| ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < n →
      Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
        (Ready.D G.β * Fintype.card V * t^2) →
      ∀ θ : ℝ, Ito.size (b t) n * (∫ ω, Balance.total G u (b t) ω
        ∂(Ready.law G v t n).map (Rotation.world G θ)) ≤
        Pay.work G.β (Ready.D G.β) t (Fintype.card V) (Fintype.card (Side E)) (Tilted.gain G u) := by
  have hD : 0 ≤ Ready.D G.β * Fintype.card V :=
    mul_nonneg (Ready.D_nonneg G.pos) (Nat.cast_nonneg _)
  have hε : 0 < (Fintype.card V : ℝ) * t :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) r.pos
  filter_upwards [Slope.bound G u v hd r.window r.pos r.hy hD r.hexp r.hL r.hη ha hε]
    with n hw hn he θ
  exact hw (Ready.valid r hv hn) he θ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop
end
