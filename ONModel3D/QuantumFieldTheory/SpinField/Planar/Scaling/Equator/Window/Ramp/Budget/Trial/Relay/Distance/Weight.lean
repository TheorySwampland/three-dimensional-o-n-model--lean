module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Averaged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
import Mathlib.Tactic.Linarith

/-! The spatial average controls the sum with the absolute smoothing
weights. The same estimate applies to either choice of distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}

def pointFactor (b : ℕ) := mass b * (2 * (b : ℝ) + 1) ^ 3

theorem pointFactor_pos (b : ℕ) : 0 < pointFactor b :=
  mul_pos (Smoothing.mass_pos b) (by positivity)

theorem weight_block (b : ℕ) (hs : 1 ≤ s) (o : Site) (F : Site → ℝ)
    (hn : ∀ x, 0 ≤ F x) :
    (∑ x ∈ box (b * s), |w b s x| * F (o + x)) ≤
      pointFactor b * ((∑ x ∈ move o (box (b * s)), F x) / (move o (box (b * s))).card) := by
  have ht : ((box (b * s)).card : ℝ) ≤ (2 * (b : ℝ) + 1) ^ 3 * (s : ℝ) ^ 3 := by
    rw [Pressure.box_card, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [(Nat.one_le_cast.mpr hs : (1 : ℝ) ≤ s)]) 3
  have hc : 0 < ((box (b * s)).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hw : mass b / (s : ℝ) ^ 3 ≤ pointFactor b / ((box (b * s)).card : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hc, pointFactor, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Smoothing.mass_pos b).le
  rw [move, Finset.sum_map, Finset.card_map, ← mul_div_assoc, ← div_mul_eq_mul_div,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    ((Smoothing.weight b hs x).trans hw) (hn (o + x))

theorem summed_gap (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (D : Finset Site) (r b : ℕ) (hs : 1 ≤ s) (o : Site) (σ : SpinConfiguration 2) :
    (∫ y, ∑ x ∈ box (b * s), |w b s x| * i.gap (moving ν D r (o + x) σ y) 1
      ∂base ν (box r)) ≤ pointFactor b * i.block ν r D o (b * s) σ := by
  have hi (x : Site) : Integrable (fun y => |w b s x| * i.gap (moving ν D r (o+x) σ y) 1)
      (base ν (box r)) :=
    (i.continuous_gap (continuous_curry σ (joint_moving ν D r (o+x))) continuous_const
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  rw [integral_finsetSum _ fun x _ => hi x]
  simp only [integral_const_mul, moving_score i hν]
  exact weight_block b hs o (fun x => i.score betaChi ν D (move x (box r)) σ)
    (fun _ => i.score_nonneg _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
