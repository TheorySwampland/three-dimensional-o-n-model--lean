module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Rotation
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope

/-! The zero-field graph at prescribed four-axis radii, tilted by a rotating
quadratic field. A common rotation transports its tilted laws exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang Real
open LayerBridge.Capacity (exchange continuous_exchange)

variable {V E : Type}

/-- Parameters of the conditional ferromagnet. -/
structure Model (V E : Type) where
  u : E → V
  v : E → V
  J : E → ℝ
  d : V → ℝ
  s : ℝ
  hJ : ∀ e, 0 ≤ J e
  hd : d ∈ Set.Icc 0 1
  hs : 0 ≤ s

namespace Model

variable (G : Model V E)

/-- Fixed lengths incur a factor at either end of each edge. -/
def bond (e : E) : ℝ := G.J e * (√(G.d (G.u e)) * √(G.d (G.v e)))

variable [Fintype V] [Fintype E]

def action (t : ℝ) (σ : V → Spin 4) : ℝ :=
  exchange G.u G.v G.bond σ + G.s * ∑ i, left G.d (swing (-t) σ) i

theorem continuous_action (t : ℝ) : Continuous (G.action t) :=
  (continuous_exchange _ _ _ _).add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_left G.d).comp (continuous_swing (-t)))))

theorem action_zero (σ : V → Spin 4) :
    G.action 0 σ = exchange G.u G.v G.bond σ + G.s * ∑ i, left G.d σ i := by
  simp only [action, neg_zero, swing_zero]

theorem action_end (σ : V → Spin 4) :
    G.action (π / 2) σ = exchange G.u G.v G.bond σ + G.s * ∑ i, right G.d σ i := by
  simp [action, left_swing]

theorem action_add (t h : ℝ) (σ : V → Spin 4) :
    G.action (t+h) (swing h σ) = G.action t σ := by
  simp only [action, exchange_swing, ← swing_add, show -(t+h)+h = -t by ring]

theorem partition_add (t h : ℝ) : partition (G.action (t+h)) = partition (G.action t) := by
  rw [partition, ← integral_swing h]
  simp only [action_add]
  rfl

theorem partition_eq (t : ℝ) : partition (G.action t) = partition (G.action 0) := by
  simpa only [zero_add] using G.partition_add 0 t

theorem mean_add_angle (t h : ℝ) (F : (V → Spin 4) → ℝ) :
    mean (G.action (t+h)) F = mean (G.action t) (fun σ => F (swing h σ)) := by
  rw [mean, G.partition_add, ← integral_swing h]
  simp only [action_add]
  rfl

theorem mean_angle (t : ℝ) (F : (V → Spin 4) → ℝ) :
    mean (G.action t) F = mean (G.action 0) (fun σ => F (swing t σ)) := by
  simpa only [zero_add] using G.mean_add_angle 0 t F

theorem action_phase (t : ℝ) (σ : V → Spin 4) :
    G.action 0 (twist 2 3 t σ) = G.action 0 σ := by
  simp only [action_zero, exchange_twist]
  simp only [left, Moderate.planar, twist, LayerBridge.Capacity.turn_other axes.ac axes.ad,
    LayerBridge.Capacity.turn_other axes.bc axes.bd]

theorem mean_phase (t : ℝ) (F : (V → Spin 4) → ℝ) :
    mean (G.action 0) F = mean (G.action 0) (fun σ => F (twist 2 3 t σ)) := by
  rw [mean, ← integral_twist 2 3 t]
  simp only [action_phase]
  rfl

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
