module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Gather

/-! # Continuity of the weighted one- and two-side records -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
open Record

variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}

theorem continuous_mass (o : ↥Ω) (s : Side) (ω : BondState s.area) :
    Continuous (Record.mass o s ω) := by
  unfold Record.mass Pin.mass
  refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
  exact (continuous_pinned _ (continuous_graphWeight ..)).comp (Pin.continuous_angle _ _ u v)

theorem continuous_value (o : ↥Ω) (s : Side) (hF : Continuous F) (ω : BondState s.area) :
    Continuous (Record.value o s F ω) := by
  unfold Record.value Pattern.single
  refine ((Cluster.continuous_inner o ω).mul (continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun v _ => ?_)).div_const _
  exact (Cluster.continuous_read o _ _ ω hF u v).mul
    ((continuous_pinned _ (continuous_graphWeight ..)).comp (Pin.continuous_angle _ _ u v))

theorem continuous_price (o : ↥Ω) (s : Side) (hF : Continuous F) (ω : BondState s.area) :
    Continuous (price o s F ω) := by
  unfold price Pattern.mean
  refine ((Cluster.continuous_inner o ω).mul
    ((continuous_const.mul ?_).mul (continuous_mass o s ω))).div_const _
  exact (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    (Cluster.continuous_read o _ _ ω hF u v).abs).div_const _

theorem continuous_both (o : ↥Ω) (s t : Side) (hF : Continuous F) (hG : Continuous G)
    (ω : BondState s.area) (ξ : BondState t.area) : Continuous (both o s t F G ω ξ).uncurry := by
  unfold both Function.uncurry Pattern.pair
  refine ((((Cluster.continuous_inner o ω).comp continuous_fst).mul
    ((Cluster.continuous_inner o ξ).comp continuous_snd)).mul ?_).div_const _
  refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun z _ => ?_
  refine (((Cluster.continuous_read o _ _ ω hF u v).comp continuous_fst).mul
    ((Cluster.continuous_read o _ _ ξ hG w z).comp continuous_snd)).mul ?_
  exact (continuous_pinned _ (continuous_graphWeight ..)).comp
    ((continuous_fixAngles _).comp (((Pin.continuous_angle _ _ u v).comp continuous_fst).prodMk
      ((Pin.continuous_angle _ _ w z).comp continuous_snd)))

theorem price_nonneg (o : ↥Ω) (s : Side) (F : Angles Ω → ℝ) (ω : BondState s.area)
    (a : Angles Ω) : 0 ≤ price o s F ω a :=
  div_nonneg (mul_nonneg (Cluster.inner_nonneg o ω a)
    (mul_nonneg (mul_nonneg (by positivity) (Pattern.mean_nonneg _))
      (Pin.mass_pos ..).le)) (mul_pos (copies_pos Ω) (total_positive o)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Score
end
