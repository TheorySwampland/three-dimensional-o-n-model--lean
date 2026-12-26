module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Layer
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Average
import Mathlib.Tactic

/-! Only a nonvanishing layer mass is needed once the vertical source bound is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law pair)

variable {a J t ε : ℝ} {m : ℕ}

theorem jump_le_one (N L : ℕ+) (hβ : 0 < β) :
    jump N L β 1 ≤ (N.val : ℝ) / β / (L.val : ℝ)^2 :=
  Stationary.mean_displacement N L hβ

theorem Ordered.of_mass (hβ : 0 < β) (ha : 0 < a)
    (hm : ∀ᶠ L in widths, a ≤ mass N L β) : Ordered N β := by
  refine ⟨a,ha,N.val / β,div_pos (Nat.cast_pos.mpr N.pos) hβ,?_⟩
  exact hm.mono fun L h => ⟨h,jump_le_one N L hβ⟩

theorem mass_error (N L : ℕ+) (β μ : ℝ) :
    μ^2 / 2 ≤ mass N L β + ∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β := by
  have h := (Direction.continuous_mean (N := N) (L := L)).norm
  have hi : Integrable (fun s => ‖layerMean s‖ ^ 2) (law N L β) :=
    FixedCenter.Large.Charge.integrable_of_continuous _ (h.pow 2)
  have hj : Integrable (fun s => (‖layerMean s‖ - μ)^2) (law N L β) :=
    FixedCenter.Large.Charge.integrable_of_continuous _ ((h.sub continuous_const).pow 2)
  rw [mass, ← integral_add hi hj]
  refine le_trans (b := ∫ _s, μ^2 / 2 ∂law N L β) ?_
    (integral_mono (integrable_const _) (hi.fun_add hj) ?_)
  · rw [integral_const, probReal_univ, one_smul]
  intro s
  dsimp only
  linarith only [sq_nonneg (2 * ‖layerMean s‖ - μ)]

theorem Ordered.of_radius (hβ : 0 < β) {μ : ℝ} (hμ : 0 < μ)
    (h : Tendsto (fun L => ∫ s, (‖layerMean s‖ - μ)^2 ∂law N L β) widths (𝓝 0)) :
    Ordered N β := by
  refine Ordered.of_mass hβ (show 0 < μ^2 / 4 by positivity) ?_
  filter_upwards [h.eventually_le_const (show 0 < μ^2 / 4 by positivity)] with L hL
  linarith only [mass_error N L β μ, hL]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
