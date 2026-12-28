module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Restriction

/-! Wiring a target into a single vertex decreases the terminal
vacuum ratio at every remaining radius. The aligned boundary
partition is obtained by measuring all angles relative to the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open LayerBridge.Twist (pinned fixAngles continuous_fixAngles integral_pinned_ratio)
open Susceptibility.Average.Rotor (relative integral_relative)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open Chain (Z)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def wire (g : NonGaussian.Bridge.Graph V E) (H : Finset V) := identify g (oneRoot H)

variable (g : NonGaussian.Bridge.Graph V E) (H : Finset V)

theorem partition (J : E → ℝ) (hJ : 0 ≤ J) :
    XY.partition (wire g H).charge J 1 =
      pinned H (XY.angleWeight g.charge J 1) 1 := by
  let G : NonGaussian.Bridge.Graph V E := ⟨g.left, g.right, J, hJ⟩
  let f := fixAngles H (1 : V → Circle)
  have hf : Continuous f := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => XY.angleWeight g.charge J 1 (f z) :=
    (XY.continuous_angleWeight _ _ _).comp hf
  have he (z : Option V → Circle) : XY.angleWeight (wire g H).charge J 1 z =
      XY.angleWeight g.charge J 1 (f (relative V z)) :=
    Thermal.Length.Weak.relative_weight G H z
  rw [XY.partition, pinned]
  simp only [he]
  exact integral_relative hw

theorem vacuum_ratio {q : Option V → ℝ} (hq : q ≤ 1) :
    Z g 1 * Z (wire g H) q ≤ Z (wire g H) 1 * Z g (q ∘ oneRoot H) := by
  have hc : (wire g H).weaken q = g.weaken (q ∘ oneRoot H) := rfl
  have hq' : q ∘ oneRoot H ≤ (1 : V → ℝ) := fun i => hq (oneRoot H i)
  have hw := g.weaken_mono hq'
  rw [Graph.weaken_one] at hw
  have he : vacuum g 1 * vacuum (wire g H) q ≤
      vacuum (wire g H) 1 * vacuum g (q ∘ oneRoot H) := by
    simp only [vacuum, Graph.weaken_one, hc]
    rw [partition g H _ (g.weaken_nonneg _), partition g H _ (wire g H).nonneg]
    exact integral_pinned_ratio H g.charge (g.weaken_nonneg _) hw
  rw [Z, Z, Z, Z, ← ENNReal.ofReal_mul (vacuum_pos g _).le,
    ← ENNReal.ofReal_mul (vacuum_pos (wire g H) _).le]
  exact ENNReal.ofReal_le_ofReal he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
end
