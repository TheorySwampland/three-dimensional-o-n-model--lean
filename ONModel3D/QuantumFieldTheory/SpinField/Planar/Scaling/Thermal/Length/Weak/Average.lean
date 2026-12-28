module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Moment

/-! The total pinned magnetization of an interior test window is
bounded by its zero-field second moment under a separated exterior pin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Filter NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open MeasureTheory hiding average
open StatisticalMechanics.LayerBridge.Twist
open Ring.Patch (fixed magnet tendsto_magnet)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    {T S : Finset I} {C t : ℝ}

theorem tilted_square (hd : Disjoint S T) (ht : 0 ≤ t)
    (hp : ∀ y, given S T (XY.angleWeight g.charge g.coupling 1) 1 y ≤
      C * marginal S (XY.angleWeight g.charge g.coupling 1) 1) :
    (∑ i ∈ S, magnet g i T t)^2 ≤
      C * ∑ i ∈ S, ∑ j ∈ S, response g 1 i j := by
  simp_rw [tilt_magnet]
  refine (square_lower S (tilt_continuous g T t) (tilt_pos g T t)).trans ?_
  have hw := XY.continuous_angleWeight g.charge g.coupling 1
  have hi {W : (I → Circle) → ℝ} (hc : Continuous W) :
      Integrable (fun z => square S z * marginal S W z) (XY.product I) :=
    ((square_continuous S).fun_mul (continuous_marginal S hc)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm := integral_mono (hi (tilt_continuous g T t)) ((hi hw).const_mul C)
    (fun z => (mul_le_mul_of_nonneg_left (tilt_marginal g hd ht hp z)
      (square_nonneg S z)).trans_eq (mul_left_comm _ _ _))
  rw [integral_const_mul, integral_marginal (tilt_continuous g T t)
    (square_continuous S) (square_depends S),
    integral_marginal hw (square_continuous S) (square_depends S), free_square] at hm
  exact hm

theorem fixed_square (hd : Disjoint S T)
    (hp : ∀ y, given S T (XY.angleWeight g.charge g.coupling 1) 1 y ≤
      C * marginal S (XY.angleWeight g.charge g.coupling 1) 1) :
    (∑ i ∈ S, fixed g i T)^2 ≤
      C * ∑ i ∈ S, ∑ j ∈ S, response g 1 i j := by
  refine le_of_tendsto ((tendsto_finsetSum S (fun i _ => tendsto_magnet g i T)).pow 2) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact tilted_square g hd ht hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
