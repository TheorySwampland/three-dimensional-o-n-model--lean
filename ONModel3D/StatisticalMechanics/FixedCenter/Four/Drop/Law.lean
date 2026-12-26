module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Result
import Mathlib.Tactic

/-! The resampled finite mesh has an absolutely continuous path law.
Each rotated left-node observation therefore has the required comparison law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop

open MeasureTheory Filter Four.Stream
open Regime (b C R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {t W P : ℝ} {n : ℕ} {u v : E → ℝ}

theorem law_ac (hd : Fill.Degree G) (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t)
    (hn : 0 < n) :
    Ready.law G v t n ≪ G.law (2*n) (Ito.size (b t) n) := by
  have h := Ready.valid r hv hn
  exact Reload.law_ac hd h.center h.cutoff
    (Resample.plan G v (C G.β t) (C G.β t ^ 2) (R G.β t) h.size _)
    (Tilted.density G v (Ito.size (b t) n))

theorem scene_ac (hd : Fill.Degree G) (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t)
    (hn : 0 < n) (θ : ℝ) (j : Fin (2*n)) :
    Orbit.scene G θ (Ready.law G v t n) j ≪ G.snap (Ito.time (b t) n j.val) :=
  Orbit.scene_ac (law_ac hd r hv hn) r.time hn θ j

theorem scene_entropy (r : Regime.Small G.β t) (hn : 0 < n)
    (he : Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
        (Ready.D G.β * Fintype.card V * t^2)) (θ : ℝ) (j : Fin (2*n)) :
    Shift.Entropy (Orbit.scene G θ (Ready.law G v t n) j) (G.snap (Ito.time (b t) n j.val))
      (Ready.D G.β * Fintype.card V * t^2) :=
  Balance.entropy_snapshot G r.time hn j.isLt.le
    (Balance.entropy_map he (Rotation.world_preserving G θ _ _))

theorem scene_support (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t)
    (hn : 0 < n) (θ : ℝ) (j : Fin (2*n)) :
    (∀ᵐ x ∂Orbit.scene G θ (Ready.law G v t n) j, Flow.Bounded (2*C G.β t) x.1) ∧
      ∀ᵐ x ∂Orbit.scene G θ (Ready.law G v t n) j, ∀ i, |x.2 i| ≤ R G.β t :=
  Orbit.scene_support G r.window ((Ready.valid r hv hn).good (C G.β t ^ 2)) θ j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Drop
end
