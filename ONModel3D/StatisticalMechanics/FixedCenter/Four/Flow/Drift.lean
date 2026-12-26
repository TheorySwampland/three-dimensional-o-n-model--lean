module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Temporal
import Mathlib.Tactic

/-! Pointwise balance of the lifted pressure. The factor one half is
already included in the definition of the leaf dissipation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Finset
open Leaf (Side partialD secondD)

private theorem balance {s r k c U V H D : ℝ} (a e : ℝ) (hs : 0 < s) (hr : 0 < r)
    (h : -V/s + 1/2 * H + (1/2+k)/r * (U/r + V/r) =
      ((1+k+c)/r - r/s) * (V/r) + D + 1/2 * ((V/r)^2 - (U/r)^2)) :
    (-V/s + a * (U/r + V/r)) + (H + (U/r + V/r)/r) / 2 -
      (D + (V/r)/r) + (r/s - e/s - a) * (V/r) =
      -(1/2 * ((U/r)^2 - (V/r)^2)) + ((a*r-k)*U - (r*e/s-c)*V)/r^2 := by
  field_simp at h ⊢
  linarith only [h]

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) (q : Base N V E)
    {s : ℝ} {x : Space E} (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true))

include hs hT

theorem drift_one (i : Side E) :
    let T := G.T q s x true
    let d := partialD (angular G t q s) T i
    let z := velocity G t q s i
    (-Leaf.central G.u G.v (G.amp q true) t s T i / s + speed G q s x i * d) +
      (secondD (angular G t q s) T i + d / T i) / 2 - (partialD z T i + z T / T i) +
      (T i / s - (unit G q s x i).re / s - speed G q s x i) * z T =
      -loss G t q s x i + deviation G t q s x i := by
  have hc := Leaf.cancel_one G.u G.v (amp_nonneg G q) t hs hT i
  dsimp only at hc ⊢
  rw [Leaf.divergence_z G.u G.v (amp_nonneg G q) t hs hT,
    Leaf.gradient _ _ (amp_nonneg G q) t hs hT i] at hc
  unfold angular velocity loss deviation
  rw [Leaf.dissipation_eq, Leaf.gradient _ _ (amp_nonneg G q) t hs hT i]
  exact balance (speed G q s x i) (unit G q s x i).re hs (hT i) hc

theorem drift_eq :
    Ito.drift (pressure G t q) (backward G t q) s x = rate G t q s x := by
  rw [Ito.drift, temporal G q hs hT t, laplacian G q t hs hT, divergence G q t hs hT,
    radial G q t hs hT, rate, sum_div, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => drift_one G t q hs hT i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
