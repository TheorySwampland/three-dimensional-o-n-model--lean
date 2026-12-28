module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Tail

/-! At small first harmonic the angular density has a uniform ratio
bound. Orthogonal pinning then compares the joint normalization to the
two separate normalizations, with no exterior twist assumption. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge
open Thermal.Ring (identify harmonic_le_pow)
open Thermal.Ring.Patch (root τ)
open Twist (given marginal)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : NonGaussian.Bridge.Graph V E) {A B : Finset V}

theorem law_le (h : τ g A B ≤ 1/8) (u : Circle) :
    law g A B 1 ≤ 2 * law g A B u := by
  have h0 := mode_eq g A B 0
  rw [pow_zero, XY.coefficient_one] at h0
  refine relative (continuous_law g A B) h0 (fun n => ?_) u
  rw [mode_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (XY.coefficient_nonneg _ g.nonneg _), mul_comm]
  refine (div_le_iff₀ (XY.partition_pos _ _ _)).mp ?_
  exact (harmonic_le_pow (identify g (root A B)) none (some none) n).trans
    (pow_le_pow_left₀ (Ring.Patch.nonneg g A B) h n)

theorem given_le (hd : Disjoint A B) (h : τ g A B ≤ 1/8) (y : V → Circle) :
    given A B (XY.angleWeight g.charge g.coupling 1) 1 y ≤
      2 * marginal A (XY.angleWeight g.charge g.coupling 1) 1 := by
  have hp := Twist.pinned_opposite g.left g.right (J := g.coupling) g.nonneg hd
    (Twist.fixAngles A 1 (fun _ => Twist.quarter))
    (fun i hi => ite_eq_left hi)
    (fun i hi => ite_eq_right (Finset.disjoint_right.mp hd hi))
  dsimp only at hp
  rw [Twist.pinned_graph_const, Twist.graphWeight_eq] at hp
  let W := XY.angleWeight g.charge g.coupling 1
  have ho : (∫ z, W z ∂XY.product V) * law g A B Twist.quarter ≤
      Twist.pinned A W 1 * Twist.pinned B W 1 := hp
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hn (z : V → Circle) : 0 < W z := Real.exp_pos _
  have hz := Twist.total_pos hw hn
  refine (Twist.given_max hd g.charge g.nonneg 1 y).trans ?_
  change law g A B 1 / Twist.pinned B W 1 ≤ 2 * (Twist.pinned A W 1 / _)
  rw [← mul_div_assoc, div_le_div_iff₀ (Twist.pinned_pos B hw hn _) hz, mul_comm (law _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (law_le g h Twist.quarter) hz.le).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ho (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
